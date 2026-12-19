import FiniteSupplement.Slices
import Interior

/-! Supplement, (1) and line 61. The data on the left are tensors in the
original basis. The whole ordered family of blocks is unique for those outputs. -/
namespace ATG.FiniteSupplement
open Matrix Finset Real
open scoped Kronecker
noncomputable section

variable {m s K N : ℕ} {a h : ℝ}

def Blocks (K : ℕ) (I : Fin s → Finset (Fin N)) : Prop :=
  (∀ i, (I i).card = K) ∧ ∀ j, ∃! i, j ∈ I i

def Realizes (K : ℕ) (T : Fin s → Term N) (I : Fin s → Finset (Fin N)) : Prop :=
  Blocks K I ∧ ∀ i, (T i).maps.output = diagonalPart (I i)

theorem sliced_part (S : Finset (Fin N)) (t : Fin N → ℂ) :
    sliced (diagonalPart S) t = diagonal (fun j => if j ∈ S then t j else 0) := by
  ext i j
  by_cases e : i = j
  · subst j
    by_cases h : i ∈ S <;>
      simp [sliced, Matrix.sum_apply, face, diagonalPart_coord, h]
  · have h (k : Fin N) : ¬ (i = k ∧ j = k) := fun a => e (a.1.trans a.2.symm)
    simp [sliced, Matrix.sum_apply, face, diagonalPart_coord, h, e]

theorem unique_blocks {T : Fin s → Term N} {I J : Fin s → Finset (Fin N)}
    (hI : Realizes K T I) (hJ : Realizes K T J) : I = J := by
  funext i
  ext j
  have e := congrArg (fun Z => coeff3 N Z (j,j,j)) ((hI.2 i).symm.trans (hJ.2 i))
  by_cases a : j ∈ I i <;> by_cases b : j ∈ J i <;>
    simp [diagonalPart_coord, a, b] at e ⊢

theorem blocks_of_slices (T : Fin s → Term N) (I : Fin s → Finset (Fin N))
    (card : ∀ i, (I i).card = K) (one : ∀ j, ∃! i, j ∈ I i)
    (out : ∀ i (t : Fin N → ℂ),
      leftMatrix (T i).maps * (middleMatrix (T i).maps t ⊗ₖ
        (1 : Matrix (Fin (T i).z) (Fin (T i).z) ℂ)) * rightMatrix (T i).maps =
        diagonal (fun j => if j ∈ I i then t j else 0)) :
    ∃! J, Realizes K T J := by
  have w : Realizes K T I := by
    refine ⟨⟨card,one⟩,?_⟩
    intro i
    apply sliced_ext
    intro t
    rw [← slice_product, out, sliced_part]
  exact ⟨I,w,fun _ h => unique_blocks h w⟩

theorem family_slices (T : Fin s → Term N) (eq : (∑ i, (T i).maps.output) = shared3 N)
    (t : Fin N → ℂ) :
    ∑ i, leftMatrix (T i).maps * (middleMatrix (T i).maps t ⊗ₖ
      (1 : Matrix (Fin (T i).z) (Fin (T i).z) ℂ)) * rightMatrix (T i).maps =
      diagonal t := by
  simp only [slice_product, ← sliced_sum, eq, sliced_diagonal]

/-- The independent, all-slices route of lines 65–69. -/
theorem collinear_rigidity (_hm : 0 < m) (hk : 0 < K) (hn : N = m*K)
    (ha : 0 < a) (hb : a < 1) (hs : s ≤ m) (T : Fin s → Term N)
    (eq : (∑ i, (T i).maps.output) = shared3 N)
    (cost : ∀ i, (T i).cost a 0 ≤ B K) :
    s = m ∧ (∀ i, (T i).x = K ∧ (T i).y = K ∧ (T i).z = 1) ∧
    ∃! I, Realizes K T I := by
  have natcost (i : Fin s) : ATGSupplement.cost a (1-a) (T i).x (T i).y (T i).z ≤ log K := by
    have b := mul_le_mul_of_nonneg_right (cost i) ln2pos.le
    rw [Term.cost, cost_units, side_zero ha, side_zero (sub_pos.mpr hb),
      B,bits, div_mul_cancel₀ _ ln2pos.ne'] at b
    exact b
  obtain ⟨es,width,I,card,one,out⟩ := ATGSupplement.question_three hs hk hn ha hb
    (fun i => (T i).x) (fun i => (T i).y) (fun i => (T i).z)
    (fun i => (T i).pos.1) (fun i => (T i).pos.2.1) (fun i => (T i).pos.2.2)
    (fun i => leftMatrix (T i).maps) (fun i => rightMatrix (T i).maps)
    (fun i => middleMatrix (T i).maps) natcost (family_slices T eq)
  exact ⟨es,width,blocks_of_slices T I card one out⟩

theorem rigidity : rigidityQuestion := by
  intro m K hm hk T eq cost
  obtain ⟨_,_,I,hI,_⟩ := collinear_rigidity (by omega : 0 < m) (by omega : 0 < K)
    rfl (by norm_num) (by norm_num) le_rfl T eq cost
  exact ⟨I,hI.1.1,hI.1.2,hI.2⟩

/-- The prescribed partition, in its prescribed order, determines a common
numbering for the A and B maps and the equality filter at C. -/
theorem block_numbering {I : Fin m → Finset (Fin N)} (hn : N = m*K) (b : Blocks K I) :
    ∃ e : Fin N ≃ Fin m × Fin K, ∀ j i, (e j).1 = i ↔ j ∈ I i := by
  choose owner inside uniq using fun j => (b.2 j : ∃ i, j ∈ I i ∧ ∀ k, j ∈ I k → k = i)
  let num := fun i => Finset.equivFinOfCardEq (b.1 i)
  let f : Fin N → Fin m × Fin K := fun j => (owner j, num (owner j) ⟨j,inside j⟩)
  have inj : Function.Injective f := by
    intro j k e
    have e₁ : owner j = owner k := congrArg Prod.fst e
    have e₂ := congrArg Prod.snd e
    change num (owner j) ⟨j,inside j⟩ = num (owner k) ⟨k,inside k⟩ at e₂
    have aux (u v : Fin m) (p : j ∈ I u) (q : k ∈ I v)
        (h : u = v) (w : num u ⟨j,p⟩ = num v ⟨k,q⟩) : j = k := by
      subst v
      exact congrArg Subtype.val ((num u).injective w)
    exact aux _ _ (inside j) (inside k) e₁ e₂
  have bij := (Fintype.bijective_iff_injective_and_card f).2 ⟨inj,by simp [hn]⟩
  refine ⟨Equiv.ofBijective f bij,?_⟩
  intro j i
  change owner j = i ↔ j ∈ I i
  exact ⟨fun h => h ▸ inside j, fun h => (uniq j i h).symm⟩

theorem prescribed_trees (hn : N = m*K) (I : Fin m → Finset (Fin N)) (b : Blocks K I) :
    ∃ T : Fin m → Maps3 N K K 1, (∑ i, (T i).output) = shared3 N ∧
      ∀ i, (T i).output = diagonalPart (I i) := by
  obtain ⟨e,he⟩ := block_numbering hn b
  let T := fun i => ((tree K).gate e N i).maps
  have coeff (i j k l) : coeff3 N (T i).output (j,k,l) =
      if (e j).1 = i ∧ j = l ∧ k = l then 1 else 0 := by
    rw [Maps3.coeff]
    unfold T
    rw [Tri.maps_rows, Tri.array, gate_value (exact_tree K) (fun _ _ _ _ => e.injective.eq_iff)]
    simp [ite_and,j.isLt]
  refine ⟨T,?_,?_⟩
  · apply coeff3_inj
    funext p
    obtain ⟨j,k,l⟩ := p
    simp [map_sum, Finset.sum_apply, coeff, shared3_coeff, diagonal3, diag3, ite_and]
  · intro i
    apply coeff3_inj
    funext p
    obtain ⟨j,k,l⟩ := p
    simp only [coeff,he,diagonalPart_coord]

theorem collinear_converse (hm : 0 < m) (hk : 0 < K) (hn : N = m*K)
    (ha : 0 < a) (hb : a < 1) (I : Fin m → Finset (Fin N)) (b : Blocks K I) :
    ∃ T : Fin m → Term N, (∑ i, (T i).maps.output) = shared3 N ∧ Realizes K T I ∧
      (∀ i, (T i).x = K ∧ (T i).y = K ∧ (T i).z = 1 ∧ (T i).cost a 0 = B K) ∧
      IsGreatest (Set.range fun i => (T i).cost a 0) (B K) := by
  obtain ⟨T,e,o⟩ := prescribed_trees hn I b
  have c : cost3 a 0 K K 1 = B K := by
    rw [(tree_tensor K a 0).2.2,delta_zero ha hb]
    ring
  refine ⟨fun i => ⟨K,K,1,⟨hk,hk,one_pos⟩,T i⟩, e, ⟨b,o⟩,
    fun _ => ⟨rfl,rfl,rfl,c⟩, ⟨⟨⟨0,hm⟩,c⟩,?_⟩⟩
  rintro _ ⟨_,rfl⟩
  exact c.le

end
end ATG.FiniteSupplement
