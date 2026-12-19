import FiniteSupplement.HalfCost
import ATG.CutMaps
import ATG.TriRanks

/-! Lines 120 and 131–133 distinguish the ranks of the actual output
from the numerical lower bound on the product of the input dimensions. -/
namespace ATG.FiniteSupplement
open ATGSupplement Matrix Finset
noncomputable section

/-- The same exceptional triple controls the two selected submatrices.
In the common-diagonal case both have full rank. -/
theorem half_cuts (Z G L : Out3 3) (a : HalfData Z G L) :
    let ranks := cuts3 (coeff3 3 Z)
    2 ≤ ranks.1 ∧ 2 ≤ ranks.2.1 ∧ (3 ≤ ranks.1 ∨ 3 ≤ ranks.2.1) ∧
      6 ≤ ranks.1*ranks.2.1 ∧
      ((∀ i j k : Fin 3, i ≠ k ∨ j ≠ k → coeff3 3 L (i,j,k) = 0) →
        3 ≤ ranks.1 ∧ 3 ≤ ranks.2.1) := by
  intro ranks
  obtain ⟨g,l,_,cl,sq,entry⟩ := (half_fixed Z G L).mp a
  obtain ⟨small,⟨p,q,r⟩,other⟩ := sparse_half l sq
  let A : Matrix (Fin 3) (Fin 3 × Fin 3) ℂ := of fun i v => coeff3 3 Z (i,v)
  let D : Matrix (Fin 3) (Fin 3 × Fin 3) ℂ := of fun j v => coeff3 3 Z (v.1,j,v.2)
  let f := fun i : Fin 3 => (i,i)
  let U := A.submatrix id f
  let V := D.submatrix id f
  have ea (i j : Fin 3) : U i j =
      (if i=j then 1 else 0) - 2*(g (i,j,j):ℂ) - (l (i,j,j):ℂ)/2 := by
    change coeff3 3 Z (i,j,j) = _
    simp only [entry,target_entry,eq_self,and_true]
  have eb (i j : Fin 3) : V i j =
      (if i=j then 1 else 0) - 2*(g (j,i,j):ℂ) - (l (j,i,j):ℂ)/2 := by
    change coeff3 3 Z (j,i,j) = _
    rw [entry,target_entry]
    simp [eq_comm]
  have la : 2 ≤ A.rank :=
    (one_bad_row U (fun i j => g (i,j,j)) (fun i j => l (i,j,j)) ea p
      (fun i j e => other _ (by simp [e]))).trans (A.rank_submatrix_le id f)
  have lb : 2 ≤ D.rank :=
    (one_bad_row V (fun i j => g (j,i,j)) (fun i j => l (j,i,j)) eb q
      (fun i j e => other _ (by simp [e]))).trans (D.rank_submatrix_le id f)
  have fa (o : ∀ i j, i ≠ j → l (i,j,j) = 0) : 3 ≤ A.rank :=
    (small_diagonal_error (Or.inr rfl) U (fun i j => g (i,j,j)) (fun i j => l (i,j,j))
      ea (fun i => small _) o).trans (A.rank_submatrix_le id f)
  have fb (o : ∀ i j, i ≠ j → l (j,i,j) = 0) : 3 ≤ D.rank :=
    (small_diagonal_error (Or.inr rfl) V (fun i j => g (j,i,j)) (fun i j => l (j,i,j))
      eb (fun i => small _) o).trans (D.rank_submatrix_le id f)
  have one : 3 ≤ A.rank ∨ 3 ≤ D.rank := by
    by_cases h : p = r
    · left
      apply fa
      intro i j ne
      apply other
      intro eq
      have u := congrArg Prod.fst eq
      have v := congrArg (fun a : Cube 3 => a.2.2) eq
      exact ne (u.trans (h.trans v.symm))
    · right
      apply fb
      intro i j _
      apply other
      intro eq
      have u := congrArg Prod.fst eq
      have v := congrArg (fun a : Cube 3 => a.2.2) eq
      exact h (u.symm.trans v)
  refine ⟨la,lb,one,?_,?_⟩
  · exact one.elim (fun v => Nat.mul_le_mul v lb) (fun v => Nat.mul_le_mul la v)
  · intro zero
    have hl (i j k : Fin 3) (off : i ≠ k ∨ j ≠ k) : l (i,j,k) = 0 := by
      have e := zero i j k off
      rw [cl,div_eq_zero_iff] at e
      exact_mod_cast e.resolve_right (by norm_num)
    exact ⟨fa (fun i j e => hl i j j (.inl e)), fb (fun i j e => hl j i j (.inr e))⟩

end
end ATG.FiniteSupplement
