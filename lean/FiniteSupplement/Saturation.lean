import FiniteSupplement.Partitions

/-! Supplement, lines 28–46 and 71–77. Apply the original capacity theorem
to the actual sum. We never ask for a budget on any summand's coefficients. -/
namespace ATG.FiniteSupplement
open Finset
open scoped Kronecker
noncomputable section

variable {s m N K x y z : ℕ}

/-- The exact specialization of (5) in the three-point note. -/
theorem exact_capacity (T : Fin s → Term N) (eq : (∑ i, (T i).maps.output) = shared3 N) :
    N ≤ ∑ i, capacity (T i).x (T i).y (T i).z := by
  apply tensor_budget (fun i => (T i).maps) (T := diagonal3 N)
  · intro p
    rw [eq, shared3_coeff]
  · exact fun _ => Int.ModEq.refl _

theorem capacity_pair (x y z : ℕ) :
    capacity x y z ≤ min (x*z) (y*z) := by
  have h := capacity_test (y := y) (x := x) (z := z) (j := min x z)
    (min_le_left ..) (min_le_right ..)
  have h' : capacity x y z ≤ min x z * y := by
    rcases le_total x z with l|l
    · simpa only [min_eq_left l, Nat.sub_self, zero_mul, zero_add] using h
    · simpa only [min_eq_right l, Nat.sub_self, mul_zero, zero_add] using h
  refine le_min ?_ ?_
  · simpa using capacity_test (y := y) (Nat.zero_le x) (Nat.zero_le z)
  · rw [mul_comm y z]
    exact h'.trans (Nat.mul_le_mul_right _ (min_le_right ..))

theorem capacity_test_all (hk : 0 < K) (p : 0 < x ∧ 0 < y ∧ 0 < z)
    (large : K ≤ capacity x y z) : Cap K x y z :=
  ⟨hk,p.1,p.2.1,p.2.2,fun _ hx hz => large.trans (capacity_test hx hz)⟩

/-- Saturation applies to the actual number s of terms, before any padding. -/
theorem capacity_full (hk : 0 < K) (hn : N = m*K) (hs : s ≤ m)
    (T : Fin s → Term N) (l : N ≤ ∑ i, capacity (T i).x (T i).y (T i).z)
    (bound : ∀ i, capacity (T i).x (T i).y (T i).z ≤ K) :
    s = m ∧ ∀ i, capacity (T i).x (T i).y (T i).z = K := by
  have r : (∑ _ : Fin s, K) ≤ N := by
    simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,hn]
      using Nat.mul_le_mul_right K hs
  have same := le_antisymm (sum_le_sum (fun i _ => bound i)) (r.trans l)
  have c : m*K ≤ s*K := by simpa only [hn,same,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul] using l
  have each := (sum_eq_sum_iff_of_le (fun i (_ : i ∈ (univ : Finset (Fin s))) => bound i)).mp same
  exact ⟨le_antisymm hs (Nat.le_of_mul_le_mul_right c hk), fun i => each i (mem_univ _)⟩

/-- Use (3) only after the two endpoint dimensions are known. The matrix
projection argument is the existing exact_blocks theorem. -/
theorem partition_after_widths (hk : 0 < K) (hn : N = s*K)
    (T : Fin s → Term N) (eq : (∑ i, (T i).maps.output) = shared3 N)
    (width : ∀ i, (T i).x = K ∧ (T i).y = K ∧ (T i).z = 1) :
    ∃! I, Realizes K T I := by
  let X := fun i => Fin (T i).x × Fin (T i).z
  let Y := fun i => Fin (T i).y × Fin (T i).z
  have small (i) : Fintype.card (X i) * Fintype.card (Y i) ≤ K*K := by
    simp [X,Y,(width i).1,(width i).2.1,(width i).2.2]
  obtain ⟨_,I,card,one,out⟩ := ATGSupplement.exact_blocks K hk
    (show Fintype.card (Fin N) = Fintype.card (Fin s)*K by simpa using hn)
    (fun i => leftMatrix (T i).maps) (fun i => rightMatrix (T i).maps)
    (fun i t => middleMatrix (T i).maps t ⊗ₖ
      (1 : Matrix (Fin (T i).z) (Fin (T i).z) ℂ)) small (family_slices T eq)
  exact blocks_of_slices T I card one out

end
end ATG.FiniteSupplement
