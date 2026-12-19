import ATG.EliminationSeries

/-! The powers here use integer exponents, including in the range
where the exponent in the manuscript is negative. -/
namespace ATG
open Finset
noncomputable section

variable {I E : Type} [Fintype I] [Fintype E] {x y z j : E → ℕ}
  {T : I → I → I → ℤ} {s : ℝ}

def penaltySum (x y z j : E → ℕ) :=
  ∑ i, ((x i-j i)*(z i-j i) + j i*y i)

theorem combined_chart_count (y : E → ℕ) (hx : ∀ i, j i ≤ x i) (hz : ∀ i, j i ≤ z i) :
    Fintype.card (AllFree x y z j) + penaltySum x y z j = Fintype.card (AllSlots x y z) ∧
    Fintype.card (AllSlots x y z) = ∑ i, z i * (x i + y i) := by
  simp only [AllFree,AllSlots,Fintype.card_sigma,penaltySum,← sum_add_distrib]
  exact ⟨sum_congr rfl fun i _ => free_count (hx i) (hz i) (y i),
    sum_congr rfl fun i _ => (chart_count (hx i) (hz i) (y i)).1⟩

theorem chart_before_extension (y : E → ℕ) (hx : ∀ i, j i ≤ x i) (hz : ∀ i, j i ≤ z i)
    (hs : 0 < s) (hs' : s < 1) :
    (1-s)^(-((∑ i, z i*(x i+y i) : ℕ) : ℤ) + penaltySum x y z j) ≤
      gradeSeries (baseIdeal x y z) s := by
  obtain ⟨e,h⟩ := combined_chart_count y hx hz
  rw [← h,← e,show -((Fintype.card (AllFree x y z j) + penaltySum x y z j : ℕ):ℤ) +
    penaltySum x y z j = -(Fintype.card (AllFree x y z j):ℤ) by omega,zpow_neg,zpow_natCast,← inv_pow]
  exact chart_grade_series y hx hz hs hs'

theorem graded_signed_lower (t : Family I x y z)
    (total : ∀ a b c, (T a b c : ℂ) = ∑ i, (t i).value a b c)
    (hx : ∀ i, j i ≤ x i) (hz : ∀ i, j i ≤ z i) (hs : 0 < s) (hs' : s < 1) :
    (1-s)^((penaltySum x y z j : ℤ)-2*Fintype.card I) ≤ gradeSeries (outIdeal T) s := by
  apply le_trans _ (graded_lower t total hx hz hs hs')
  have c := (combined_chart_count y hx hz).1
  have e : (penaltySum x y z j : ℤ)-2*Fintype.card I =
      (Fintype.card (AllSlots x y z):ℤ) -
      ((Fintype.card (AllFree x y z j) + (Fintype.card I + Fintype.card I) : ℕ) : ℤ) := by omega
  rw [e,zpow_sub₀ (sub_pos.mpr hs').ne',zpow_natCast,zpow_natCast,inv_pow,div_eq_mul_inv]

theorem signed_compare {A R : ℕ} {H : ℝ}
    (hs' : s < 1) (lower : (1-s)^((A:ℤ)-2*R) ≤ H)
    (upper : H ≤ ((1+s)/(1-s))^R) :
    (1-s)^((A:ℤ)-R) ≤ (1+s)^R := by
  have p := sub_pos.mpr hs'
  have t := lower.trans upper
  rw [div_pow,le_div_iff₀ (by positivity)] at t
  rw [show (A:ℤ)-R = ((A:ℤ)-2*R)+R by ring,zpow_add₀ p.ne',zpow_natCast]
  exact t

theorem signed_budget {A R : ℕ}
    (bound : ∀ s : ℝ, 0 < s → s < 1 → (1-s)^((A:ℤ)-R) ≤ (1+s)^R) : R ≤ A := by
  apply seriesBudget
  intro t ht ht'
  have b := bound (1-t) (sub_pos.mpr ht') (by linarith)
  rwa [sub_sub_cancel,show 1+(1-t) = 2-t by ring,zpow_sub₀ ht.ne',zpow_natCast,
    zpow_natCast,div_le_iff₀ (by positivity)] at b

theorem graded_chart_bound [DecidableEq I] (t : Family I x y z) (ht : ModDiag T)
    (total : ∀ a b c, (T a b c : ℂ) = ∑ i, (t i).value a b c)
    (hx : ∀ i, j i ≤ x i) (hz : ∀ i, j i ≤ z i) :
    Fintype.card I ≤ penaltySum x y z j := by
  apply signed_budget
  intro s hs hs'
  exact signed_compare hs' (graded_signed_lower t total hx hz hs hs')
    (graded_upper I ht hs hs')
