import ATG.Capacity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace ATG
open Real
noncomputable section

theorem two_log_minimum :
    let s := 1/(2*log 2)
    0 < s ∧ HasDerivAt (fun t => 2*t - bits t) 0 s ∧
    IsMinOn (fun t => 2*t - bits t) (Set.Ioi 0) s ∧
    0 ≤ 2*s - bits s := by
  intro s
  have p := ln2pos
  have pos : 0 < s := by unfold s; positivity
  have e : (2*log 2)*s = 1 := mul_div_cancel₀ _ (by positivity)
  refine ⟨pos,?_,?_,?_⟩
  · have d := ((hasDerivAt_id' s).const_mul (2:ℝ)).sub
      ((Real.hasDerivAt_log pos.ne').div_const (log 2))
    rw [show 2*1-s⁻¹/log 2 = 0 by unfold s; field_simp; ring] at d
    exact d
  · intro t ht
    have pt : 0 < t := ht
    have g := Real.log_le_sub_one_of_pos (div_pos pt pos)
    rw [Real.log_div pt.ne' pos.ne',show t/s = t*(2*log 2) by unfold s; field_simp] at g
    change 2*s-bits s ≤ 2*t-bits t
    unfold bits
    field_simp
    linarith
  · have small : s ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith [ln2.1])
    have h := div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos pos.le small) p.le
    exact sub_nonneg.mpr (h.trans (by positivity))

theorem bits_le_twice {t : ℝ} (ht : 0 < t) : bits t ≤ 2*t := by
  obtain ⟨_,_,m,h⟩ := two_log_minimum
  exact sub_nonneg.mp (h.trans (m (show t ∈ Set.Ioi 0 from ht)))

theorem bits_le_from_max {w : ℝ} (hw : 1 ≤ w) : bits w ≤ w := by
  have h := max_bits_ratio.1.2 (show bits w / w ∈ (fun v => bits v / v) '' Set.Ici 1 from
    ⟨w,hw,rfl⟩)
  exact (div_le_iff₀ (zero_lt_one.trans_le hw)).mp
    (h.trans max_bits_ratio.2.le) |>.trans_eq (one_mul _)
