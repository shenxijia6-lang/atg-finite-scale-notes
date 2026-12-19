import Mathlib.Analysis.Calculus.Deriv.Mul
import ATG.Geometry
import ATG.Four
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace ATG
noncomputable section
open Real Filter Topology

def path (v u : ℝ) := side 1 u + side 1 (v-u) + side 1 v

-- R is the retained number of labels. No assertion about local maps.
structure Route (R : ℕ) (v u F : ℝ) : Prop where
  witness : ∃ a b c p q r : ℕ, Four R a b c p q r ∧
    cost4 (side 1 u) (side 1 (v-u)) (side 1 v) (side 2 v) (side 2 u) 3 a b c p q r ≤ F
  tree : F ≤ path v u * B R

variable {R : ℕ} {v u : ℝ}

theorem Route.eq (w : Route R v u F) (hv : 0 < v) (vs : v ≤ 1/(6*√R))
    (hu : |u| ≤ v/2) : F = path v u * B R := by
  obtain ⟨a,b,c,p,q,r,W,hh⟩ := w.witness
  have rp := W.left.k
  have h1 := side_ge 1 u
  have h2 := side_ge 1 (v-u)
  have h3 := side_ge 1 v
  have m : path v u - 3 ≤ 7*v^2/4 := by
    unfold path
    obtain ⟨l,t⟩ := abs_le.mp hu
    nlinarith [side_bound (by norm_num : (0:ℝ) < 1) u,
      side_bound (by norm_num : (0:ℝ) < 1) (v-u),
      side_bound (by norm_num : (0:ℝ) < 1) v]
  have small : 12*R*(7*v^2/4) < 1 := by
    have h := (le_div_iff₀ (by positivity : (0:ℝ) < 6*√R)).mp vs
    have t := pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow, mul_pow, sq_sqrt (by positivity)] at t
    nlinarith
  unfold path at m
  exact le_antisymm w.tree ((fourExclusion W h1 h2 h3
    (by linarith [side_ge 2 v] : side 1 u+side 1 (v-u)-side 2 v ≤ 7*v^2/4)
    (by linarith [side_ge 2 u] : side 1 (v-u)+side 1 v-side 2 u ≤ 7*v^2/4)
    m (by positivity) small).1.trans hh)

theorem path_deriv (v : ℝ) : HasDerivAt (path v) (-v / side 1 v) 0 := by
  have x := hasDerivAt_id' (0:ℝ)
  have l := ((x.pow 2).const_add ((1:ℝ)^2)).sqrt (by norm_num)
  have r := (((x.const_sub v).pow 2).const_add ((1:ℝ)^2)).sqrt (by dsimp; positivity)
  convert (l.add r).add_const (side 1 v) using 1 <;> try rfl
  unfold side
  simp
  ring

theorem crossing {F : ℝ → ℝ} (hr : 2 ≤ R) (hv : 0 < v) (vs : v ≤ 1/(6*√R))
    (model : ∀ u : ℝ, |u| ≤ v/2 → Route R v u (F u)) :
    HasDerivAt F (-v / side 1 v * B R) 0 ∧ -v / side 1 v * B R < 0 := by
  have er : F =ᶠ[𝓝 0] fun u => path v u * B R := by
    have t : ContinuousAt (fun u : ℝ => |u|) 0 := by fun_prop
    filter_upwards [t.eventually_lt (continuousAt_const (y := v/2)) (by simpa using half_pos hv)]
      with u hu
    exact (model u hu.le).eq hv vs hu.le
  exact ⟨er.hasDerivAt_iff.mpr ((path_deriv v).mul_const _),
    mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_neg_of_pos hv)
      (by linarith [side_ge 1 v])) (B_pos hr)⟩

-- Explicit piecewise perimeter increment after the convex hull case split.
def outside (u : ℝ) := (side 1 u + side 2 u - 3)/2
def hullDiff (u : ℝ) := if u < 0 then outside u else 0
def factor (u : ℝ) := (1/(side 1 u+1)+1/(side 2 u+2))/2

theorem outside_eq (u : ℝ) : outside u = u^2*factor u := by
  unfold outside factor
  linear_combination (side_diff (by norm_num : (0:ℝ) < 1) u)/2 +
    (side_diff (by norm_num : (0:ℝ) < 2) u)/2

theorem continuous_factor : ContinuousAt factor 0 := by
  unfold factor side
  fun_prop (disch := positivity)

theorem outside_coeff : Tendsto (fun u => hullDiff u / u^2) (𝓝[<] (0:ℝ)) (𝓝 (3/8)) := by
  have h : factor 0 = 3/8 := by
    unfold factor
    rw [side_zero (by norm_num : (0:ℝ) < 1), side_zero (by norm_num : (0:ℝ) < 2)]
    norm_num
  rw [← h]
  apply (continuous_factor.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  change u < 0 at hu
  rw [hullDiff, if_pos hu, outside_eq]
  have := hu.ne
  field_simp

theorem hull_deriv : HasDerivAt hullDiff 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have t : ContinuousAt (fun u : ℝ => min u 0 * factor u) 0 :=
    (continuousAt_id.min continuousAt_const).mul continuous_factor
  have e : Tendsto (fun u : ℝ => min u 0 * factor u) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (t.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
  apply e.congr'
  filter_upwards with u
  simp only [zero_add, smul_eq_mul, hullDiff, lt_self_iff_false, if_false, sub_zero]
  split
  next h =>
    rw [min_eq_left h.le, outside_eq]
    have := h.ne
    field_simp
  next h => rw [min_eq_right (le_of_not_gt h), zero_mul, mul_zero]
