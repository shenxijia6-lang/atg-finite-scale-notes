import Mathlib.Tactic.LinearCombination
import ATG.Capacity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FunProp

namespace ATG
noncomputable section
open Real Filter Topology

def side (a h : ℝ) := √(a^2+h^2)
def delta (a h : ℝ) := (side a h + side (1-a) h - 1)/2
def mu (a : ℝ) := min a (1-a)

theorem side_ge (a h : ℝ) : a ≤ side a h :=
  le_sqrt_of_sq_le (by nlinarith [sq_nonneg h])

theorem side_sq (a h : ℝ) : side a h ^ 2 = a^2+h^2 :=
  sq_sqrt (by positivity)

theorem side_diff {a : ℝ} (ha : 0 < a) (h : ℝ) :
    side a h - a = h^2/(side a h+a) := by
  apply (eq_div_iff (by linarith [side_ge a h] : side a h+a ≠ 0)).mpr
  nlinarith [side_sq a h]

theorem side_zero {a : ℝ} (ha : 0 < a) : side a 0 = a := by
  simpa using sub_eq_zero.mp (show side a 0 - a = 0 by rw [side_diff ha]; norm_num)

theorem side_bound {a : ℝ} (ha : 0 < a) (h : ℝ) :
    side a h - a ≤ h^2/(2*a) := by
  rw [side_diff ha]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [side_ge a h])

variable {a : ℝ} (ha : 0 < a) (hb : a < 1)
include ha hb

theorem delta_formula (h : ℝ) :
    delta a h = h^2/2*(1/(side a h+a)+1/(side (1-a) h+(1-a))) := by
  unfold delta
  linear_combination (side_diff ha h)/2 + (side_diff (sub_pos.mpr hb) h)/2

theorem delta_upper (h : ℝ) : delta a h ≤ h^2/(4*a*(1-a)) := by
  have p := sub_pos.mpr hb
  have e : h^2/(4*a*(1-a)) = (h^2/(2*a)+h^2/(2*(1-a)))/2 := by
    field_simp
    ring
  rw [e]
  unfold delta
  linarith [side_bound ha h, side_bound p h]

theorem delta_zero : delta a 0 = 0 := by rw [delta_formula ha hb]; norm_num

theorem delta_pos {h : ℝ} (hh : h ≠ 0) : 0 < delta a h := by
  rw [delta_formula ha hb]
  have t : 0 < side a h+a := by linarith [side_ge a h]
  have s : 0 < side (1-a) h+(1-a) := by linarith [side_ge (1-a) h]
  positivity

theorem delta_coeff : Tendsto (fun h => delta a h/h^2) (𝓝[≠] 0)
    (𝓝 (1/(4*a*(1-a)))) := by
  let f := fun h => (1/(side a h+a)+1/(side (1-a) h+(1-a)))/2
  have p := sub_pos.mpr hb
  have t : ContinuousAt f 0 := by
    unfold f side
    fun_prop (disch := positivity)
  have e : f 0 = 1/(4*a*(1-a)) := by
    unfold f
    rw [side_zero ha, side_zero p]
    field_simp
    ring
  rw [← e]
  apply (t.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  change h ≠ 0 at hh
  rw [delta_formula ha hb]
  unfold f
  field_simp

theorem coefficients (h : ℝ) :
    0 ≤ delta a h ∧ delta a h ≤ side a h ∧ delta a h ≤ side (1-a) h := by
  have p := side_ge a h
  have q := side_ge (1-a) h
  have u := side_sq a h
  have v := side_sq (1-a) h
  unfold delta
  refine ⟨by linarith, ?_, ?_⟩
  · by_contra! t
    nlinarith
  · by_contra! t
    nlinarith
