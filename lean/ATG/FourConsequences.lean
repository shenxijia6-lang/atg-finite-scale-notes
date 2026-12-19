import ATG.Region
import ATG.Counterexample

namespace ATG
open Real Filter Topology
noncomputable section
variable {R N Q : ℕ} {ε v u : ℝ}

theorem moving_region (hr : 1 ≤ R) (hv : 0 < v) (vs : v ≤ 1/(6*√R)) (hu : |u| ≤ v/2) :
    saved (moving v u) ≤ 7*v^2/4 ∧ 7*v^2/4 ≤ 7/(144*R) ∧ moving v u ∈ region R := by
  have rp : 0 < R := hr
  have h1 := side_ge 1 u
  have h2 := side_ge 1 (v-u)
  have h3 := side_ge 1 v
  have m : path v u - 3 ≤ 7*v^2/4 := by
    unfold path
    obtain ⟨l,t⟩ := abs_le.mp hu
    nlinarith [side_bound (by norm_num : (0:ℝ) < 1) u,
      side_bound (by norm_num : (0:ℝ) < 1) (v-u),
      side_bound (by norm_num : (0:ℝ) < 1) v]
  have hh : 7*v^2/4 ≤ 7/(144*R) := by
    have h := (le_div_iff₀ (by positivity : (0:ℝ) < 6*√R)).mp vs
    have t := pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow, mul_pow, sq_sqrt (by positivity)] at t
    apply (le_div_iff₀ (by positivity : (0:ℝ) < 144*R)).mpr
    nlinarith
  have p : 1 ≤ shortest (moving v u) := by
    norm_num [shortest,moving,d12,d23,d34,length,show side 1 (-v) = side 1 v by simp [side]]
    exact ⟨h1,h2,h3⟩
  have l : saved (moving v u) ≤ 7*v^2/4 := by
    apply le_trans (b := path v u-3) _ m
    norm_num [path,saved,routeLength,moving,d12,d23,d34,d13,d24,d14,length,
      show side 1 (-v) = side 1 v by simp [side],show side 2 (-u) = side 2 u by simp [side],
      side_zero (show (0:ℝ) < 3 by norm_num)]
    constructor <;> linarith [side_ge 2 v,side_ge 2 u]
  refine ⟨l,hh,lt_of_le_of_lt (l.trans hh) ?_⟩
  apply lt_of_lt_of_le _ (div_le_div_of_nonneg_right p (by positivity : (0:ℝ) ≤ 12*R))
  field_simp
  norm_num

theorem inward_outward (hn : 1 ≤ N) (hq : 1 ≤ Q) (he : 0 ≤ ε) (hs : ε < 1)
    (hr : 2 ≤ retain N 0 ε) (hv : 0 < v) (vs : v ≤ 1/(6*√(retain N 0 ε))) (noG : Bool) :
    let F := movingMin N Q ε noG v
    (∀ᶠ u in 𝓝[>] (0:ℝ), movingHull v u = movingHull v 0 ∧ F u < F 0) ∧
    (∀ᶠ u in 𝓝[<] (0:ℝ), movingHull v 0 < movingHull v u ∧ F 0 < F u) := by
  intro F
  obtain ⟨d,p⟩ := moving_deriv hn hq he hs hr hv vs noG
  have ev : ∀ᶠ u in 𝓝[≠] (0:ℝ), u⁻¹*(F u-F 0) < 0 := by
    simpa [F] using d.tendsto_slope_zero.eventually (gt_mem_nhds p)
  have zero : movingHull v 0 = fixedSemi v := by
    rw [moving_formula hv (by linarith)]
    simp [hullDiff]
  constructor
  · filter_upwards [ev.filter_mono (nhdsGT_le_nhdsNE _),self_mem_nhdsWithin,
      (eventually_lt_nhds (half_pos hv)).filter_mono nhdsWithin_le_nhds] with t s ht l
    change 0 < t at ht
    refine ⟨?_,?_⟩
    · rw [moving_formula hv l.le,zero,hullDiff,if_neg ht.not_gt,add_zero]
    · by_contra! z
      exact (not_lt.mpr (mul_nonneg (inv_pos.mpr ht).le (sub_nonneg.mpr z))) s
  · filter_upwards [ev.filter_mono (nhdsLT_le_nhdsNE _),self_mem_nhdsWithin] with t s ht
    change t < 0 at ht
    refine ⟨?_,?_⟩
    · rw [zero,moving_formula hv (by linarith),hullDiff,if_pos ht,outside_eq]
      have a : 0 < factor t := by unfold factor side; positivity
      exact lt_add_of_pos_right _ (mul_pos (sq_pos_of_ne_zero ht.ne) a)
    · by_contra! z
      exact (not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos
        (inv_nonpos.mpr ht.le) (sub_nonpos.mpr z))) s

theorem every_size_crossing (hn : 2 ≤ N) (hq : 1 ≤ Q) (noG : Bool) :
    ∃ v : ℝ, 0 < v ∧ HasDerivAt (movingHull v) 0 0 ∧
      ∃ D : ℝ, D < 0 ∧ HasDerivAt (movingMin N Q 0 noG v) D 0 := by
  let v := 1/(6*√(N:ℝ))
  have n0 : 0 < N := by omega
  have hv : 0 < v := by unfold v; positivity
  obtain ⟨d,p,h⟩ := quad_crossing n0 hq (le_refl 0) zero_lt_one
    (by rw [exact_size]; exact hn) hv (by rw [exact_size]) noG
  exact ⟨v,hv,h,_,p,d⟩

theorem smallest_crossing (hq : 1 ≤ Q) (noG : Bool) :
    HasDerivAt (movingHull (1/10)) 0 0 ∧
    HasDerivAt (movingMin 2 Q 0 noG (1/10)) (-(1/10)/side 1 (1/10)) 0 := by
  have h : (1:ℝ)/10 ≤ 1/(6*√(retain 2 0 0)) := by
    rw [exact_size, Nat.cast_ofNat]
    have l : √(2:ℝ) ≤ 5/3 := sqrt_le_iff.mpr (by constructor <;> norm_num)
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  have t := quad_crossing (by decide : 1 ≤ 2) hq (le_refl 0) zero_lt_one
    (by rw [exact_size]) (by norm_num : (0:ℝ) < 1/10) h noG
  exact ⟨t.2.2,by simpa using t.1⟩
