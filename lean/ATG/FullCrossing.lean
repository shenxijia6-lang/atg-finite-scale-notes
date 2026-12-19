import ATG.CrossingGeometry

namespace ATG
open Real Filter Topology
noncomputable section

variable {N R q : ℕ} {ε v u : ℝ}

theorem moving_bounds (hr : 1 ≤ R) (hv : 0 < v) (vs : v ≤ 1/(6*√R)) (hu : |u| ≤ v/2) :
    let p := moving v u
    1 ≤ shortest p ∧ 2 ≤ d13 p ∧ 2 ≤ d24 p ∧ 3 ≤ d14 p ∧
    saved p ≤ routeLength p-3 ∧
    routeLength p-3 ≤ (u^2+(v-u)^2+v^2)/2 ∧
    (u^2+(v-u)^2+v^2)/2 ≤ 7*v^2/4 ∧
    7*v^2/4 ≤ 7/(144*R) ∧ 7/(144*R) < shortest p/(12*R) := by
  intro p
  have rp : 0 < R := hr
  have h₁ : 1 ≤ shortest p := by
    norm_num [p,shortest,moving,d12,d23,d34,length,show side 1 (-v) = side 1 v by simp [side]]
    exact ⟨side_ge 1 u,side_ge 1 (v-u),side_ge 1 v⟩
  have h₂ : 2 ≤ d13 p := by simpa [p,d13,moving,length] using side_ge 2 v
  have h₃ : 2 ≤ d24 p := by simpa [p,d24,moving,length,show (3:ℝ)-1 = 2 by norm_num] using side_ge 2 (-u)
  have h₄ : 3 ≤ d14 p := by simpa [p,d14,moving,length] using side_ge 3 0
  refine ⟨h₁,h₂,h₃,h₄,?_,?_,?_,(moving_region hr hv vs hu).2.1,?_⟩
  · obtain ⟨a,b,c,_⟩ := savings p
    unfold saved routeLength
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  · norm_num [p,moving,routeLength,d12,d23,d34,length,
      show side 1 (-v) = side 1 v by simp [side]]
    linarith [side_bound (by norm_num : (0:ℝ) < 1) u,
      side_bound (by norm_num : (0:ℝ) < 1) (v-u),
      side_bound (by norm_num : (0:ℝ) < 1) v]
  · obtain ⟨l,t⟩ := abs_le.mp hu
    nlinarith
  · apply lt_of_lt_of_le _ (div_le_div_of_nonneg_right h₁ (by positivity : (0:ℝ) ≤ 12*R))
    field_simp
    norm_num

theorem outward_slope {F : ℝ → ℝ} {D : ℝ} (hd : HasDerivAt F D 0) :
    Tendsto (fun t : ℝ => (F (-t)-F 0)/t) (𝓝[>] 0) (𝓝 (-D)) := by
  have h : Tendsto Neg.neg (𝓝[>] (0:ℝ)) (𝓝[≠] 0) := by
    have t := tendsto_neg_nhdsGT (a := (0:ℝ))
    rw [neg_zero] at t
    exact t.mono_right (nhdsLT_le_nhdsNE _)
  simpa [Function.comp_def,div_eq_mul_inv,mul_comm] using (hd.tendsto_slope_zero.comp h).neg

structure CrossingAt (v : ℝ) (F : ℝ → ℝ) (R : ℕ) : Prop where
  height : 0 < v ∧ v ≤ 1/(6*√R)
  closed : IsClosed (convexHull ℝ (triple 3 2 v))
  edge : ((1:ℝ),(0:ℝ)) ∈ openSegment ℝ ((0:ℝ),(0:ℝ)) ((3:ℝ),(0:ℝ)) ∧
    segment ℝ ((0:ℝ),(0:ℝ)) ((3:ℝ),(0:ℝ)) ⊆ frontier (convexHull ℝ (triple 3 2 v))
  outer : ∀ u ≤ v/2, triple 3 2 v ⊆ (convexHull ℝ (quadPoints v u)).extremePoints ℝ
  positions : ∀ u ≤ v/2,
    (((1:ℝ),u) ∈ convexHull ℝ (triple 3 2 v) ↔ 0 ≤ u) ∧
    (((1:ℝ),u) ∈ (convexHull ℝ (quadPoints v u)).extremePoints ℝ ↔ u < 0)
  inside : ∀ u, 0 < u → u < v/2 → ((1:ℝ),u) ∈ interior (convexHull ℝ (triple 3 2 v))
  outsideEdges : ∀ u < 0,
    segment ℝ ((0:ℝ),(0:ℝ)) ((1:ℝ),u) ⊆ frontier (convexHull ℝ (quadPoints v u)) ∧
    segment ℝ ((1:ℝ),u) ((3:ℝ),(0:ℝ)) ⊆ frontier (convexHull ℝ (quadPoints v u))
  formula : ∀ u, |u| ≤ v/2 → moving v u ∈ region R ∧ F u = path v u * B R
  fixed : ∀ u, 0 ≤ u → u ≤ v/2 → movingHull v u = fixedSemi v
  change : ∀ u < 0, movingHull v u - fixedSemi v = (side 1 u + side 2 u - 3)/2 ∧
    |movingHull v u - movingHull v 0 - 3/8*u^2| ≤ 9/128*u^4
  perimeter : HasDerivAt (movingHull v) 0 0
  derivative : HasDerivAt F (-v / side 1 v * B R) 0 ∧ -v / side 1 v * B R < 0
  inward : ∀ᶠ u in 𝓝[>] (0:ℝ), movingHull v u = movingHull v 0 ∧ F u < F 0
  outward : ∀ᶠ u in 𝓝[<] (0:ℝ), movingHull v 0 < movingHull v u ∧ F 0 < F u
  slope : Tendsto (fun t : ℝ => (F (-t)-F 0)/t) (𝓝[>] 0) (𝓝 (v / side 1 v * B R)) ∧
    0 < v / side 1 v * B R

theorem F4_full_crossing (hn : 1 ≤ N) (hq : 1 ≤ q) (he : 0 ≤ ε) (hs : ε < 1)
    (hr : 2 ≤ retain N 0 ε) (hv : 0 < v) (vs : v ≤ 1/(6*√(retain N 0 ε))) (noG : Bool) :
    CrossingAt v (fun u => F4 (moving v u) noG N q ε) (retain N 0 ε) := by
  obtain ⟨d,p,e⟩ := F4_crossing hn hq he hs hr hv vs noG
  have step := inward_outward hn hq he hs hr hv vs noG
  rw [← F4_moving N q he noG v] at step
  refine ⟨⟨hv,vs⟩,fixed_hull_closed v,base_boundary hv,fun _ hu => fixed_vertices hv hu,
    fun _ hu => ⟨interior_test hv hu,moving_vertex hv hu⟩,fun _ => strictly_inside hv,
    fun _ => replacement_edges hv,fun _ hu =>
      ⟨(moving_region (omitted he hs hn).1 hv vs hu).2.2,F4_path hn hq he hs hv vs noG hu⟩,
    ?_,?_,e,⟨d,p⟩,step.1,step.2,?_⟩
  · intro u hu h
    rw [moving_formula hv h,hullDiff,if_neg hu.not_gt,add_zero]
  · intro u hu
    refine ⟨?_,moving_hull_error hv hu⟩
    rw [moving_formula hv (by linarith),hullDiff,if_pos hu,add_sub_cancel_left]
    rfl
  · simpa only [neg_div,neg_mul,neg_neg] using And.intro (outward_slope d) (neg_pos.mpr p)

theorem F4_every_size (hn : 2 ≤ N) (hq : 1 ≤ q) (noG : Bool) :
    ∃ v, CrossingAt v (fun u => F4 (moving v u) noG N q 0) N := by
  have hn' : 1 ≤ N := by omega
  let v := 1/(6*√(N:ℝ))
  have hv : 0 < v := by unfold v; positivity
  refine ⟨v,?_⟩
  simpa only [exact_size] using F4_full_crossing hn' hq (le_refl 0) zero_lt_one
    (by rw [exact_size]; exact hn) hv (by rw [exact_size]) noG

theorem F4_smallest (hq : 1 ≤ q) (noG : Bool) :
    CrossingAt (1/10) (fun u => F4 (moving (1/10) u) noG 2 q 0) 2 := by
  have h : (1:ℝ)/10 ≤ 1/(6*√(retain 2 0 0)) := by
    rw [exact_size, Nat.cast_ofNat]
    have l : √(2:ℝ) ≤ 5/3 := sqrt_le_iff.mpr (by constructor <;> norm_num)
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  simpa only [exact_size] using F4_full_crossing (show 1 ≤ 2 by decide) hq
    (le_refl 0) zero_lt_one (by rw [exact_size]) (by norm_num : (0:ℝ) < 1/10) h noG
