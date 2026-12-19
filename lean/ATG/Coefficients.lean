import ATG.Paths

namespace ATG
open Real Filter Topology
noncomputable section
variable {a : ℝ} {d q : ℕ}

/-- Apply a scalar weight to the two iterated limits. The identities
need only hold on positive sizes and the punctured height domain. -/
theorem weighted_limits {F f : ℕ → ℝ → ℝ} (b : Bounds a d F)
    {g : ℝ → ℝ} {c : ℝ} (hg : Tendsto g (𝓝[≠] 0) (𝓝 c)) (baseValue : ℝ)
    (eq : ∀ n : ℕ, 0 < n → ∀ h : ℝ, h ≠ 0 → f n h = baseValue + J a d F n h * g h) :
    Tendsto (fun h => limUnder atTop (fun n => f n h)) (𝓝[≠] (0:ℝ)) (𝓝 (baseValue+c)) ∧
    Tendsto (fun n => limUnder (𝓝[≠] (0:ℝ)) (f n)) atTop (𝓝 (baseValue+2*c)) := by
  constructor
  · apply (hg.const_add baseValue).congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    have v := ((b.scale (show h ≠ 0 from hh)).mul_const (g h)).const_add baseValue
    rw [one_mul] at v
    have t : Tendsto (fun n => f n h) atTop (𝓝 (baseValue+g h)) := by
      apply v.congr'
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact (eq n hn h hh).symm
    exact t.limUnder_eq.symm
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have t : Tendsto (f n) (𝓝[≠] 0) (𝓝 (baseValue + 2*c)) := by
      apply ((hg.const_mul 2).const_add baseValue).congr'
      filter_upwards [b.flat hn,self_mem_nhdsWithin] with h hj hh
      rw [eq n hn h hh,hj]
    exact t.limUnder_eq.symm

theorem per_bit_limits (ha : 0 < a) (hb : a < 1) (hd : 2 ≤ d) (hq : 1 ≤ q) (noG : Bool) :
    let f := fun n h => repeated a d q noG n h / B (d^n)
    Tendsto (fun h => limUnder atTop (fun n => f n h)) (𝓝[≠] (0:ℝ)) (𝓝 1) ∧
    Tendsto (fun n => limUnder (𝓝[≠] (0:ℝ)) (f n)) atTop (𝓝 1) := by
  intro f
  have b := repeated_bounds ha hb hd hq noG
  have t := (delta_at_zero ha hb).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  suffices h : ∀ n : ℕ, 0 < n → ∀ h : ℝ, h ≠ 0 →
      f n h = 1 + J a d (repeated a d q noG) n h * delta a h by
    simpa using weighted_limits b t 1 h
  intro n hn h hh
  have p := delta_pos ha hb hh
  have k := B_pos (Nat.one_lt_pow hn.ne' b.hd)
  unfold f J
  rw [b.base hn]
  field_simp
  ring

theorem quadratic_limits (ha : 0 < a) (hb : a < 1) (hd : 2 ≤ d) (hq : 1 ≤ q) (noG : Bool) :
    let f := fun n h => (repeated a d q noG n h / B (d^n) - 1)/h^2
    Tendsto (fun h => limUnder atTop (fun n => f n h)) (𝓝[≠] (0:ℝ)) (𝓝 (1/(4*a*(1-a)))) ∧
    Tendsto (fun n => limUnder (𝓝[≠] (0:ℝ)) (f n)) atTop (𝓝 (1/(2*a*(1-a)))) := by
  intro f
  have b := repeated_bounds ha hb hd hq noG
  have p := sub_pos.mpr hb
  have e : 2*(1/(4*a*(1-a))) = 1/(2*a*(1-a)) := by field_simp; norm_num
  suffices g : ∀ n : ℕ, 0 < n → ∀ h : ℝ, h ≠ 0 →
      f n h = 0 + J a d (repeated a d q noG) n h * (delta a h/h^2) by
    simpa only [zero_add,e] using weighted_limits b (delta_coeff ha hb) 0 g
  intro n hn h hh
  have z := delta_pos ha hb hh
  have k := B_pos (Nat.one_lt_pow hn.ne' b.hd)
  unfold f J
  rw [b.base hn]
  field_simp
  ring
