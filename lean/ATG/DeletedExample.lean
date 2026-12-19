import ATG.SharedProduct
import Mathlib.Data.Set.Card

/-! Original four-coordinate middle space. The projection deletes 11 only. -/
namespace ATG
open TensorProduct Finset
noncomputable section

abbrev BinaryPair := Fin 2 × Fin 2

def allowedPair : Fin 3 → BinaryPair := ![(0,0),(0,1),(1,0)]

theorem allowedPair_injective : Function.Injective allowedPair := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem allowedPair_range :
    Set.range allowedPair = {w : BinaryPair | w ≠ (1,1)} := by
  ext ⟨i,j⟩
  change (∃ x, allowedPair x = (i,j)) ↔ (i,j) ≠ (1,1)
  fin_cases i <;> fin_cases j <;> decide

def binaryTree : Tensor3 (Fin 2) BinaryPair (Fin 2) :=
  ∑ i : Fin 2, ∑ j : Fin 2, (basisVec i ⊗ₜ[ℂ] basisVec (i,j)) ⊗ₜ[ℂ] basisVec j

def deleteMiddle : Vec BinaryPair →ₗ[ℂ] Vec BinaryPair :=
  fromColumns (fun w => if w = (1,1) then 0 else basisVec w)

def deletedTree : Tensor3 (Fin 2) BinaryPair (Fin 2) :=
  ∑ i : Fin 3, (basisVec (allowedPair i).1 ⊗ₜ[ℂ] basisVec (allowedPair i)) ⊗ₜ[ℂ]
    basisVec (allowedPair i).2

theorem delete_coordinate :
    TensorProduct.map (TensorProduct.map LinearMap.id deleteMiddle) LinearMap.id binaryTree =
      deletedTree := by
  simp [binaryTree,deletedTree,deleteMiddle,allowedPair,Fin.sum_univ_two,
    Fin.sum_univ_three,add_assoc]

theorem rank_full_rows {n : ℕ} {J : Type} [Fintype J] (M : Matrix (Fin n) J ℂ)
    (f : Fin n → J) (h : ∀ i j, M i (f j) = if i = j then 1 else 0) :
    M.rank = n := by
  apply le_antisymm
  · simpa using M.rank_le_card_height
  have e : M.submatrix id f = 1 := by
    ext i j; rw [Matrix.one_apply]; exact h i j
  have t := M.rank_submatrix_le id f
  simpa only [e,Matrix.rank_one,Fintype.card_fin] using t

theorem lastPair : (![(0,0),(0,1),(1,0)] : Fin 3 → BinaryPair) 2 = (1,0) := rfl

theorem deletedTree_ranks : cuts3 (coordinates3 _ _ _ deletedTree) = (2,3,2) := by
  unfold cuts3
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · apply rank_full_rows _ (fun j => ((j,0),0))
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [deletedTree,Matrix.of_apply,Fin.sum_univ_three,coordinates3_pure,basis_apply,allowedPair,lastPair]
  · let M := Matrix.of (fun (y : BinaryPair) (v : BinaryPair) =>
      coordinates3 _ _ _ deletedTree (v.1,y,v.2))
    change M.rank = 3
    have formula (y v : BinaryPair) : M y v =
        ∑ i : Fin 3, basisVec (allowedPair i) y *
          (basisVec (allowedPair i).1 v.1 * basisVec (allowedPair i).2 v.2) := by
      simp only [M,Matrix.of_apply,deletedTree,map_sum,Finset.sum_apply,coordinates3_pure]
      apply sum_congr rfl; intro i _
      ring
    apply le_antisymm
    · simpa using rank_factor M (fun y (i : Fin 3) => basisVec (allowedPair i) y)
        (fun i v => basisVec (allowedPair i).1 v.1 * basisVec (allowedPair i).2 v.2) formula
    · have e : M.submatrix allowedPair allowedPair = 1 := by
        ext i j
        rw [Matrix.submatrix_apply,formula,Matrix.one_apply]
        fin_cases i <;> fin_cases j <;>
          norm_num [Fin.sum_univ_three,basis_apply,allowedPair,lastPair]
      have t := M.rank_submatrix_le allowedPair allowedPair
      simpa only [e,Matrix.rank_one,Fintype.card_fin] using t
  · apply rank_full_rows _ (fun j => ((0,j),0))
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [deletedTree,Matrix.of_apply,Fin.sum_univ_three,coordinates3_pure,basis_apply,allowedPair,lastPair]

open scoped Classical in
theorem deletedTree_not_independent {I : Type} [Fintype I] (d : I → ℕ) (A B C : I → Prop)
    (hd : ∀ i, 0 < d i) (cover : ∀ i, A i ∨ B i ∨ C i) :
    cuts3 (coordinates3 _ _ _ (independentProduct d A B C)) ≠
      cuts3 (coordinates3 _ _ _ deletedTree) := by
  rw [deletedTree_ranks]
  exact independent_not_232 d A B C hd cover

theorem three_not_coset {G : Type} [Group G] (hG : Nat.card G = 4)
    (S : Set G) (hs : S.ncard = 3) (H : Subgroup G) (x : G) :
    S ≠ (H : Set G) ∧ S ≠ (fun y => x * y) '' (H : Set G) ∧
      S ≠ (fun y => y * x) '' (H : Set G) := by
  have d := H.card_subgroup_dvd_card
  have h : (H : Set G).ncard ≠ 3 := by
    intro e
    rw [← Nat.card_coe_set_eq] at e
    change Nat.card H = 3 at e
    rw [hG,e] at d
    exact (by decide : ¬ 3 ∣ 4) d
  refine ⟨fun e => h (e ▸ hs),?_,?_⟩
  · intro e
    rw [e,Set.ncard_image_of_injective (f := fun y => x * y) _ (Equiv.mulLeft x).injective] at hs
    exact h hs
  · intro e
    rw [e,Set.ncard_image_of_injective (f := fun y => y * x) _ (Equiv.mulRight x).injective] at hs
    exact h hs

theorem three_readers_relabel :
    let e := Equiv.ofInjective allowedPair allowedPair_injective
    let f := fromColumns (fun x => basisVec (e.symm x))
    let T := ∑ x : Set.range allowedPair,
      (basisVec x ⊗ₜ[ℂ] basisVec x) ⊗ₜ[ℂ] basisVec x
    TensorProduct.map (TensorProduct.map f f) f T = shared3 3 := by
  intro e f T
  unfold T shared3
  rw [← Equiv.sum_comp e]
  simp [f]
