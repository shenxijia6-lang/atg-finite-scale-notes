import ATG.Questions
import FourLabels

/-! Supplement, lines 5–11, 171–175 and 228.
The B input of Maps3 is (s,β). In the right factor of (10) the row is
(β,s) and the column is the output. This is a transpose over ℂ. -/
namespace ATG.FiniteSupplement
open Matrix Finset
open scoped Kronecker
noncomputable section
variable {N x y z : ℕ}

/-- A coordinate slice, retaining the order A,B,C. -/
def face (T : Out3 N) (k : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => coeff3 N T (i,j,k)

def sliced (T : Out3 N) (t : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ k, t k • face T k

theorem sliced_coordinate (T : Out3 N) (k : Fin N) :
    sliced T (Pi.single k 1) = face T k := by
  simp [sliced, Pi.single_apply, ite_smul]

theorem sliced_ext {T U : Out3 N} (eq : ∀ t, sliced T t = sliced U t) : T = U := by
  apply coeff3_inj
  funext p
  obtain ⟨i,j,k⟩ := p
  have e := eq (Pi.single k 1)
  rw [sliced_coordinate, sliced_coordinate] at e
  exact congrArg (fun M => M i j) e

theorem sliced_sum {s : ℕ} (T : Fin s → Out3 N) (t : Fin N → ℂ) :
    sliced (∑ i, T i) t = ∑ i, sliced (T i) t := by
  ext i j
  simp only [sliced, Matrix.sum_apply, Matrix.smul_apply, face, of_apply, map_sum,
    Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_comm

theorem sliced_diagonal (t : Fin N → ℂ) :
    sliced (shared3 N) t = diagonal t := by
  ext i j
  by_cases e : i = j
  · subst j
    simp [sliced, Matrix.sum_apply, face, shared3_coeff, diagonal3, diag3]
  · have h (k : Fin N) : ¬ (i = k ∧ j = k) := fun a => e (a.1.trans a.2.symm)
    simp [sliced, Matrix.sum_apply, face, shared3_coeff, diagonal3, diag3, h, e]

def leftMatrix (T : Maps3 N x y z) : Matrix (Fin N) (Fin x × Fin z) ℂ :=
  Matrix.of fun i a => T.rows.left i a.1 a.2

def rightMatrix (T : Maps3 N x y z) : Matrix (Fin y × Fin z) (Fin N) ℂ :=
  Matrix.of fun b j => T.rows.right j b.2 b.1

def middleFace (T : Maps3 N x y z) (k : Fin N) : Matrix (Fin x) (Fin y) ℂ :=
  Matrix.of (T.rows.out k)

def middleMatrix (T : Maps3 N x y z) (t : Fin N → ℂ) : Matrix (Fin x) (Fin y) ℂ :=
  ∑ k, t k • middleFace T k

theorem face_product (T : Maps3 N x y z) (k : Fin N) :
    leftMatrix T * (middleFace T k ⊗ₖ (1 : Matrix (Fin z) (Fin z) ℂ)) *
      rightMatrix T = face T.output k := by
  ext i j
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, leftMatrix, rightMatrix, middleFace, face, of_apply,
    Maps3.coeff, Tri.array, Tri.value]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, mul_assoc, mul_comm (T.rows.out k a _)]

theorem slice_product (T : Maps3 N x y z) (t : Fin N → ℂ) :
    leftMatrix T * (middleMatrix T t ⊗ₖ (1 : Matrix (Fin z) (Fin z) ℂ)) *
      rightMatrix T = sliced T.output t := by
  have h : middleMatrix T t ⊗ₖ (1 : Matrix (Fin z) (Fin z) ℂ) =
      ∑ k, t k • (middleFace T k ⊗ₖ (1 : Matrix (Fin z) (Fin z) ℂ)) := by
    ext ⟨a,u⟩ ⟨b,v⟩
    simp only [Matrix.kronecker_apply, middleMatrix, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.sum_mul, mul_assoc]
  rw [h, Matrix.mul_sum, Matrix.sum_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, face_product, sliced]

/-- Reassemble a genuine local map at C from its coordinate rows. -/
def fromFaces (A : Matrix (Fin N) (Fin x × Fin z) ℂ)
    (D : Matrix (Fin y × Fin z) (Fin N) ℂ)
    (M : Fin N → Matrix (Fin x) (Fin y) ℂ) : Maps3 N x y z :=
  Tri.maps {
    left := fun i a s => A i (a,s)
    right := fun j s b => D (b,s) j
    out := fun k a b => M k a b }

theorem fromFaces_coeff (A : Matrix (Fin N) (Fin x × Fin z) ℂ)
    (D : Matrix (Fin y × Fin z) (Fin N) ℂ)
    (M : Fin N → Matrix (Fin x) (Fin y) ℂ) (i j k : Fin N) :
    coeff3 N (fromFaces A D M).output (i,j,k) =
      (A * (M k ⊗ₖ (1 : Matrix (Fin z) (Fin z) ℂ)) * D) i j := by
  have e := (face_product (fromFaces A D M) k).symm
  simp only [fromFaces, leftMatrix, middleFace, rightMatrix, Tri.maps_rows] at e
  exact congrArg (fun R => R i j) e

theorem single_of_maps (T : Maps3 N x y z) (p : 0 < x ∧ 0 < y ∧ 0 < z)
    (e : T.output = shared3 N) : ATGSupplement.Single N x y z := by
  refine ⟨p.1, p.2.1, p.2.2, leftMatrix T, rightMatrix T, middleMatrix T, ?_⟩
  intro t
  rw [slice_product, e, sliced_diagonal]

/-- No linear dependence on t is postulated for the supplied family M. -/
theorem recover_single (A : Matrix (Fin N) (Fin x × Fin z) ℂ)
    (D : Matrix (Fin y × Fin z) (Fin N) ℂ)
    (M : (Fin N → ℂ) → Matrix (Fin x) (Fin y) ℂ)
    (h : ∀ t, A * (M t ⊗ₖ (1 : Matrix (Fin z) (Fin z) ℂ)) * D = diagonal t) :
    (fromFaces A D (fun k => M (Pi.single k 1))).output = shared3 N := by
  apply coeff3_inj
  funext p
  obtain ⟨i,j,k⟩ := p
  rw [fromFaces_coeff, h, shared3_coeff]
  simp only [diagonal_apply, Pi.single_apply, diagonal3, diag3]
  split_ifs <;> simp_all

theorem single_iff :
    ATGSupplement.Single N x y z ↔
      (0 < x ∧ 0 < y ∧ 0 < z) ∧ ∃ T : Maps3 N x y z, T.output = shared3 N := by
  constructor
  · rintro ⟨p,q,r,A,D,M,h⟩
    exact ⟨⟨p,q,r⟩, _, recover_single A D M h⟩
  · rintro ⟨p,T,h⟩
    exact single_of_maps T p h

theorem cost_units (a h : ℝ) (x y z : ℕ) :
    cost3 a h x y z * Real.log 2 =
      ATGSupplement.cost (side a h) (side (1-a) h) x y z := by
  unfold cost3 ATGSupplement.cost B bits
  field_simp [ln2pos.ne']

end
end ATG.FiniteSupplement
