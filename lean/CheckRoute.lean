import WireResults

namespace DraftChecks
open ATG ATGSupplement
noncomputable section
variable {N x y z : ℕ}

theorem log_excess (hn : 0 < N) (f : Single N x y z) (hz : 2 ≤ z) :
    1/8 < bits (11/10) ∧ bits (11/10) ≤ gap N x z + gap N y z := by
  have h := product_gap hn f hz
  have u : Real.log 2 < 8*Real.log (11/10) := by
    have v := Real.log_lt_log (by norm_num) (show (2:ℝ) < (11/10)^8 by norm_num)
    rw [Real.log_pow] at v
    norm_num at v
    exact v
  constructor
  · unfold bits
    apply (lt_div_iff₀ ln2pos).mpr
    linarith
  · unfold gap B bits
    field_simp [ln2pos]
    linarith

theorem bridge_from_slices (hn : 0 < N) (f : Single N x y z) :
    B z ≤ 6 * (N:ℝ) * (gap N x z + gap N y z) := by
  have hx := f.1
  have hy := f.2.1
  have hz := f.2.2.1
  obtain ⟨l,r,c⟩ := f.cuts
  have nonneg := add_nonneg (gap_nn hn hx hz l) (gap_nn hn hy hz r)
  by_cases h : z = 1
  · subst z
    rw [B_one]
    exact mul_nonneg (by positivity) nonneg
  have h8 := (log_excess hn f (by omega)).1.trans_le (log_excess hn f (by omega)).2
  have hc := B_mono hn c
  rw [B_mul hx hy] at hc
  have t : 2 * B z ≤ gap N x z + gap N y z + B N := by unfold gap; linarith
  have n : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have le : B N ≤ N := bits_le (by positivity)
  have h1 := mul_le_mul_of_nonneg_right n nonneg
  have h2 := mul_le_mul_of_nonneg_left h8.le (by positivity : 0 ≤ (N:ℝ))
  linarith

theorem path_from_slices {a h : ℝ} (hn : 0 < N) (ha : 0 < a) (hb : a < 1)
    (f : Single N x y z) (small : delta a h ≤ mu a / (20*N))
    (cheap : cost3 a h x y z ≤ (side a h + side (1-a) h) * B N) :
    x = N ∧ y = N ∧ z = 1 := by
  have hx := f.1
  have hy := f.2.1
  have hz := f.2.2.1
  obtain ⟨l,r,_⟩ := f.cuts
  have u := gap_nn hn hx hz l
  have v := gap_nn hn hy hz r
  have d := (coefficients ha hb h).1
  have w := bridge_from_slices hn f
  have eq : cost3 a h x y z - (side a h + side (1-a) h) * B N =
      side a h * gap N x z + side (1-a) h * gap N y z - 2 * delta a h * B z := by
    rw [cost_identity a h N]
    unfold delta
    ring
  have bound : (mu a - 12*N*delta a h) * (gap N x z + gap N y z) ≤ 0 := by
    have s1 : mu a ≤ side a h := (min_le_left _ _).trans (side_ge a h)
    have s2 : mu a ≤ side (1-a) h := (min_le_right _ _).trans (side_ge _ h)
    linarith [mul_le_mul_of_nonneg_right s1 u, mul_le_mul_of_nonneg_right s2 v,
      mul_le_mul_of_nonneg_left w d]
  have p := ATG.FiniteSupplement.near_positive hn ha hb small
  have zero : gap N x z + gap N y z ≤ 0 := by
    by_contra! k
    exact (not_lt_of_ge bound) (mul_pos p k)
  have z0 : B z ≤ 0 := w.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) zero)
  have ez : z = 1 := B_inj hz one_pos (by rw [B_one]; exact le_antisymm z0 (B_nn hz))
  have ux : gap N x z = 0 := by linarith
  have vy : gap N y z = 0 := by linarith
  exact ⟨B_inj hx hn (by simpa [gap, ez, sub_eq_zero] using ux),
    B_inj hy hn (by simpa [gap, ez, sub_eq_zero] using vy),ez⟩

end
end DraftChecks
