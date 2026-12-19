import ATG.Crossing

namespace ATG
noncomputable section

theorem side_error {a : ℝ} (ha : 0 < a) (h : ℝ) :
    0 ≤ h^2/(2*a) - (side a h-a) ∧
    h^2/(2*a) - (side a h-a) ≤ h^4/(8*a^3) := by
  refine ⟨sub_nonneg.mpr (side_bound ha h), ?_⟩
  have p : 0 < side a h + a := by linarith [side_ge a h]
  have eq : h^2/(2*a) - (side a h-a) = h^4/(2*a*(side a h+a)^2) := by
    rw [side_diff ha]
    field_simp
    nlinarith [congrArg (fun x => x*h^2) (side_sq a h)]
  rw [eq]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have b := pow_le_pow_left₀ (by positivity) (show 2*a ≤ side a h+a by linarith [side_ge a h]) 2
  nlinarith [mul_le_mul_of_nonneg_left b ha.le]

theorem delta_error {a : ℝ} (ha : 0 < a) (hb : a < 1) (h : ℝ) :
    |delta a h - h^2/(4*a*(1-a))| ≤ (h^4/(8*a^3)+h^4/(8*(1-a)^3))/2 := by
  have p := sub_pos.mpr hb
  rw [abs_of_nonpos (sub_nonpos.mpr (delta_upper ha hb h))]
  have e : h^2/(4*a*(1-a)) = (h^2/(2*a)+h^2/(2*(1-a)))/2 := by
    field_simp
    ring
  rw [e]
  unfold delta
  linarith [(side_error ha h).2, (side_error p h).2]

theorem hull_error {u : ℝ} (hu : u < 0) :
    |hullDiff u - 3/8*u^2| ≤ 9/128*u^4 := by
  rw [hullDiff, if_pos hu, outside]
  obtain ⟨a,b⟩ := side_error (show (0:ℝ) < 1 by norm_num) u
  obtain ⟨c,d⟩ := side_error (show (0:ℝ) < 2 by norm_num) u
  rw [abs_of_nonpos (by linarith)]
  linarith
