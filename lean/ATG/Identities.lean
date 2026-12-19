import ATG.Exponential

namespace ATG
noncomputable section
open Real
variable {K x y z : ℕ} {a h : ℝ}

theorem square_cuts (a h : ℝ) (hz : 2 ≤ z) :
    z*z ≥ z^2 ∧ cost3 a h z z z = Delta a h * B (z^2) ∧ capacity z z z < z^2 := by
  have zp : 0 < z := by omega
  refine ⟨by rw [pow_two],?_,?_⟩
  · rw [B_pow]
    unfold cost3 Delta delta
    push_cast
    ring
  · have p := capacity_test (y := z) (show 1 ≤ z from zp) zp
    have e : z = (z-1)+1 := by omega
    nlinarith
