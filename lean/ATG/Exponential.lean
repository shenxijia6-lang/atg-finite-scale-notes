import ATG.Paths

namespace ATG
open Real Filter Topology
noncomputable section

variable {a rate : ℝ} {d q : ℕ} {h r : ℕ → ℝ}

theorem exponential_small (hd : 2 ≤ d) (hp : 0 < rate)
    (hr : Tendsto r atTop (𝓝 0))
    (e : ∀ᶠ n in atTop, delta a (h n) = ((d:ℝ)^n)^(-rate+r n)) :
    Tendsto (fun n => delta a (h n)) atTop (𝓝 0) := by
  have t := tendsto_pow_atTop_atTop_of_one_lt
    (by exact_mod_cast hd : (1:ℝ) < d)
  apply tendsto_const_nhds.squeeze'
    ((tendsto_rpow_neg_atTop (half_pos hp)).comp t)
  · filter_upwards [e] with n hn
    rw [hn]; positivity
  · filter_upwards [e,hr.eventually (gt_mem_nhds (half_pos hp)), t.eventually (eventually_ge_atTop 1)]
      with n hn small big
    rw [hn]
    exact rpow_le_rpow_of_exponent_le big (by linarith)

theorem exponential_ratio (ha : 0 < a) (hb : a < 1) (hd : 2 ≤ d)
    (hr : Tendsto r atTop (𝓝 0))
    (e : ∀ᶠ n in atTop, delta a (h n) = ((d:ℝ)^n)^(-rate+r n)) :
    Tendsto (fun n => bits (mu a/(20*delta a (h n))) / B (d^n)) atTop (𝓝 rate) := by
  have hp : 0 < mu a := lt_min ha (sub_pos.mpr hb)
  have dp : 0 < d := by omega
  have z := (tendsto_const_nhds (x := bits (mu a/20))).div_atTop (bits_grow hd)
  have val := z.sub (hr.const_add (-rate))
  rw [add_zero, zero_sub, neg_neg] at val
  apply val.congr'
  filter_upwards [eventually_gt_atTop 0,e] with n hn eq
  have t := B_pos (Nat.one_lt_pow (Nat.ne_of_gt hn) (show 1 < d from hd))
  have aux : bits (((d:ℝ)^n)^(-rate+r n)) = (-rate+r n)*B (d^n) := by
    unfold B bits
    rw [Nat.cast_pow, log_rpow (by positivity),mul_div_assoc]
  rw [eq, ← div_div, bits_div (by positivity : 0 < mu a/20) (by positivity), aux, sub_div,
    mul_div_cancel_right₀ _ t.ne']

theorem normalized_finite {D T G W : ℝ} (hd : 0 < D) (ht : 0 < T)
    (h : (1+D)*T + D*min T W ≤ G) :
    1+min 1 (W/T) ≤ (G-T)/(D*T) := by
  have e : min 1 (W/T) = min T W / T := by
    simpa only [div_self ht.ne'] using min_div_div_right ht.le T W
  rw [e,le_div_iff₀ (by positivity), add_mul,one_mul,
    show min T W/T*(D*T) = D*min T W by field_simp]
  linarith

theorem exponential_bounds (ha : 0 < a) (hb : a < 1) (hd : 2 ≤ d) (hq : 1 ≤ q)
    (hp : 0 < rate) (hr : Tendsto r atTop (𝓝 0))
    (e : ∀ᶠ n in atTop, delta a (h n) = ((d:ℝ)^n)^(-rate+r n)) (noG : Bool) :
    let j := fun n => J a d (repeated a d q noG) n (h n)
    1+min 1 rate ≤ liminf j atTop ∧ liminf j atTop ≤ limsup j atTop ∧ limsup j atTop ≤ 2 := by
  intro j
  have dp : 0 < d := by omega
  have mp : 0 < mu a := lt_min ha (sub_pos.mpr hb)
  have b := repeated_bounds ha hb hd hq noG
  have small := (exponential_small hd hp hr e).eventually
    (gt_mem_nhds (by positivity : 0 < mu a / 20))
  let w := fun n => 1+min 1 (bits (mu a/(20*delta a (h n))) / B (d^n))
  have lim : Tendsto w atTop (𝓝 (1+min 1 rate)) :=
    (tendsto_const_nhds.min (exponential_ratio ha hb hd hr e)).const_add 1
  have ev : ∀ᶠ n in atTop, 1 ≤ j n ∧ j n ≤ 2 ∧ w n ≤ j n := by
    filter_upwards [eventually_gt_atTop 0,small,e] with n hn s eq
    have p : 0 < delta a (h n) := by rw [eq]; positivity
    have hne : h n ≠ 0 := by
      intro h0; rw [h0,delta_zero ha hb] at p; exact lt_irrefl _ p
    have g := b.estimates hn hne
    refine ⟨g.1,g.2.1,?_⟩
    have t := B_pos (Nat.one_lt_pow hn.ne' b.hd)
    have dn : 1 ≤ d^n := Nat.one_le_pow _ _ dp
    have l := (triangle_finite (b := 0) ha hb dn Nat.one_pos hq (le_refl 0) zero_lt_one
      (by rw [exact_size]; exact dn) (h n) noG).2.1 p s.le
    simp only [single_block,exact_size] at l
    unfold j J
    rw [b.base hn]
    exact normalized_finite p t l
  have upper := isBoundedUnder_of_eventually_le (ev.mono fun _ z => z.2.1)
  have lower := isBoundedUnder_of_eventually_ge (ev.mono fun _ z => z.1)
  exact ⟨lim.liminf_eq.ge.trans (liminf_le_liminf (ev.mono fun _ z => z.2.2)
      lim.isBoundedUnder_ge upper.isCoboundedUnder_ge),
    liminf_le_limsup upper lower,
    limsup_le_of_le lower.isCoboundedUnder_le (ev.mono fun _ z => z.2.1)⟩
