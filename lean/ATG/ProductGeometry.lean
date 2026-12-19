import ATG.LabelFamily

/-! The quantity in the common star bound of §1.2 for a fixed product.
No lower bound on the number of readers other than nonemptiness. -/
namespace ATG
open Finset
open scoped Classical
noncomputable section

variable {S : Type} (P : S ↪ Plane) (Y : LabelFamily S)

def placedSemi := semi (convexHull ℝ (Set.range P))
def placedDiameter := Metric.diam (point '' Set.range P)
def LabelFamily.starSum (o : Plane) : ℝ :=
  ∑ i, B (Y.d i) * ∑ s ∈ Y.readers i, length o (P s)

def LabelFamily.powerWeight (n : ℕ) := ∑ _ : Fin n, Y.weight P
def LabelFamily.starCost (n : ℕ) (o : Plane) :=
  (∑ _ : Fin n, Y.starSum P o) - Y.powerWeight P n

theorem LabelFamily.power_weight (n : ℕ) :
    Y.powerWeight P n = n * Y.weight P := by simp [powerWeight]

theorem LabelFamily.zero_area [Finite S] (h : placedSemi P = 0) : Y.weight P = 0 := by
  apply le_antisymm _ (Y.weight_nonneg P)
  unfold weight
  apply sum_nonpos
  intro i _
  have u := (Y.readers i).finite_toSet.image P
  have v := ((Y.readers i).coe_nonempty.mpr (Y.used i)).image P
  have hs : P '' (Y.readers i : Set S) ⊆ Set.range P := Set.image_subset_range _ _
  have w : semi (convexHull ℝ (P '' (Y.readers i : Set S))) ≤ placedSemi P := by
    rw [finite_semi u v]
    exact le_trans (semi_mono (Set.finite_range P) v hs)
      (finite_semi (Set.finite_range P) (v.mono hs)).ge
  exact mul_nonpos_of_nonpos_of_nonneg (w.trans h.le) (B_nn (Y.pos i))

variable [Fintype S]

theorem placedSemi_nonneg [Nonempty S] : 0 ≤ placedSemi P := by
  rw [placedSemi,finite_semi (Set.finite_range P) (Set.range_nonempty P)]
  exact semi_nonneg (Set.finite_range P) (Set.range_nonempty P)

theorem placedDistance (s t : S) : length (P s) (P t) ≤ placedDiameter P := by
  rw [length_dist,placedDiameter]
  apply Metric.dist_le_diam_of_mem ((Set.finite_range P).image _).isBounded
  · exact Set.mem_image_of_mem _ (Set.mem_range_self _)
  · exact Set.mem_image_of_mem _ (Set.mem_range_self _)

theorem LabelFamily.star_le (s : S) :
    Y.starSum P (P s) ≤ placedDiameter P * B Y.allCount := by
  rw [Y.all_bits,mul_sum]
  apply sum_le_sum
  intro i _
  have top := sum_le_sum (s := Y.readers i) fun t _ => placedDistance P s t
  rw [sum_const,nsmul_eq_mul] at top
  exact (mul_le_mul_of_nonneg_left top (B_nn (Y.pos i))).trans_eq (by ring)

theorem LabelFamily.power_star_le (n : ℕ) (s : S) :
    Y.starCost P n (P s) ≤
      placedDiameter P * B (Fintype.card (Cells (Y.localPower n))) := by
  rw [starCost,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,power_weight,Y.power_count,B_pow]
  have h := Y.weight_nonneg P
  exact (sub_le_self _ (by positivity)).trans
    ((mul_le_mul_of_nonneg_left (Y.star_le P s) (Nat.cast_nonneg n)).trans_eq (by ring))
