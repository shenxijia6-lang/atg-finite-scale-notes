import ATG.Count
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.RingTheory.Localization.FractionRing

/-!
Zero-product chart of §4. The independent coordinates are actual entries
of the two matrices. Working at the generic point makes the open condition
det U ≠ 0 algebraic and includes the empty pivot block.
-/
namespace ATG
open Matrix MvPolynomial
noncomputable section

variable {K : Type} [Field K] [Algebra ℂ K] {x y z j : ℕ}

theorem generic_unit {t : Fin j × Fin j → K} (ht : AlgebraicIndependent ℂ t) :
    IsUnit (Matrix.of fun a b : Fin j => t (a,b)).det := by
  let U : Matrix (Fin j) (Fin j) (MvPolynomial (Fin j × Fin j) ℂ) :=
    Matrix.of fun a b => X (a,b)
  let ev := MvPolynomial.eval (fun ab : Fin j × Fin j => if ab.1 = ab.2 then (1:ℂ) else 0)
  have heu : ev.mapMatrix U = 1 := by
    ext a b
    simp [ev, U, RingHom.mapMatrix_apply, Matrix.one_apply]
  have hd : U.det ≠ 0 := by
    intro h
    have he := ev.map_det U
    rw [h, map_zero, heu, det_one] at he
    exact zero_ne_one he
  have ht' : (aeval t).mapMatrix U = Matrix.of fun a b => t (a,b) := by
    ext a b
    simp [U]
  rw [← ht', ← AlgHom.map_det, isUnit_iff_ne_zero]
  exact (algebraicIndependent_iff_injective_aeval.mp ht).ne (show U.det ≠ 0 from hd)
    |>.trans_eq (map_zero _)

abbrev Free (x y z j : ℕ) :=
  (Fin j × Fin j) ⊕ (Fin j × Fin (z-j)) ⊕ (Fin (x-j) × Fin j) ⊕ (Fin (z-j) × Fin y)

abbrev Slots (x y z : ℕ) := (Fin x × Fin z) ⊕ (Fin z × Fin y)

theorem free_count (hx : j ≤ x) (hz : j ≤ z) (y : ℕ) :
    Fintype.card (Free x y z j) + ((x-j)*(z-j) + j*y) = Fintype.card (Slots x y z) := by
  simp only [Free, Slots, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have h : x*z + z*y = (j+(x-j))*(j+(z-j)) + (j+(z-j))*y := by
    rw [Nat.add_sub_of_le hx, Nat.add_sub_of_le hz]
  rw [h]
  ring

theorem zero_chart (hx : j ≤ x) (hz : j ≤ z) {t : Free x y z j → K}
    (ht : AlgebraicIndependent ℂ t) :
    ∃ A : Matrix (Fin x) (Fin z) K, ∃ B : Matrix (Fin z) (Fin y) K, A*B = 0 ∧
      ∀ d, (∃ a b, A a b = t d) ∨ (∃ a b, B a b = t d) := by
  let U : Matrix (Fin j) (Fin j) K := Matrix.of fun a b => t (.inl (a,b))
  let V : Matrix (Fin j) (Fin (z-j)) K := Matrix.of fun a b => t (.inr (.inl (a,b)))
  let W : Matrix (Fin (x-j)) (Fin j) K := Matrix.of fun a b => t (.inr (.inr (.inl (a,b))))
  let H : Matrix (Fin (z-j)) (Fin y) K := Matrix.of fun a b => t (.inr (.inr (.inr (a,b))))
  have unit : IsUnit U.det := generic_unit (ht.comp Sum.inl Sum.inl_injective)
  let A := fromBlocks U V W (W * (U⁻¹ * V))
  let B := fromRows (-(U⁻¹ * V * H)) H
  have eq : A * B = 0 := by
    unfold A B
    rw [fromBlocks_mul_fromRows, Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc,
      mul_nonsing_inv_cancel_left U V unit, ← Matrix.mul_assoc W, neg_add_cancel, neg_add_cancel,
      fromRows_zero]
  let f : Fin x ≃ Fin j ⊕ Fin (x-j) :=
    (finCongr (Nat.add_sub_of_le hx).symm).trans finSumFinEquiv.symm
  let g : Fin z ≃ Fin j ⊕ Fin (z-j) :=
    (finCongr (Nat.add_sub_of_le hz).symm).trans finSumFinEquiv.symm
  refine ⟨A.submatrix f g, B.submatrix g id, ?_, ?_⟩
  · rw [submatrix_mul_equiv, eq]; rfl
  · rintro (⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩)
    · left; exact ⟨f.symm (.inl a), g.symm (.inl b), by simp [A,U]⟩
    · left; exact ⟨f.symm (.inl a), g.symm (.inr b), by simp [A,V]⟩
    · left; exact ⟨f.symm (.inr a), g.symm (.inl b), by simp [A,W]⟩
    · right; exact ⟨g.symm (.inr a), b, by simp [B,H]⟩

abbrev RatField (D : Type) := FractionRing (MvPolynomial D ℂ)

def coord (D : Type) : D → RatField D :=
  (algebraMap (MvPolynomial D ℂ) (RatField D)) ∘ MvPolynomial.X

theorem independent_coord (D : Type) : AlgebraicIndependent ℂ (coord D) :=
  (algebraicIndependent_X D ℂ).map'
    (f := IsScalarTower.toAlgHom ℂ (MvPolynomial D ℂ) (RatField D))
    (IsFractionRing.injective _ _)
