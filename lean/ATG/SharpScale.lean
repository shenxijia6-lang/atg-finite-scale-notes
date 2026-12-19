import ATG.Scale

/-! T11–14. Keep the exact entropy term in the normalized estimate and
choose a comparison family separately at every scale where it is needed. -/
namespace ATG
open Real Filter Topology
noncomputable section

variable {a h x y z : ℝ} {N d : ℕ}

theorem linear_ratio_strict (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : x < z) (ht : 0 < theta z y) :
    (x+y)/theta x y < (z+y)/theta z y := by
  have h : theta z y < theta x y := by unfold theta; linarith
  exact (div_lt_div_of_pos_right (by linarith : x+y < z+y) (ht.trans h)).trans_le
    (div_le_div_of_nonneg_left (by linarith) ht h.le)

theorem entropy_slope (hx : 0 < x) (hy : 0 ≤ y) (ht : 0 < theta x y) :
    0 ≤ (-(1-y)*bits x - y*bits y)/(theta x y)^2 := by
  have t : x + y < 1 := by unfold theta at ht; linarith
  have E : bits x ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (log_nonpos hx.le (by linarith)) ln2pos.le
  have F : bits y ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (log_nonpos hy (by linarith)) ln2pos.le
  exact div_nonneg (sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hy F).trans
    (mul_nonneg_of_nonpos_of_nonpos (by linarith) E))) (sq_nonneg _)

theorem entropy_zero_continuous (hy : y < 1) :
    ContinuousAt (fun t => entropy t y / theta t y) 0 := by
  apply ContinuousAt.div
  · unfold entropy theta; fun_prop
  · unfold theta; fun_prop
  · unfold theta; linarith

def Budget.scaleLoss (p : Budget) (a h : ℝ) (N : ℕ) :=
  let x := alpha p.ε
  let y := beta p.b p.q
  Delta a h * B p.m / (delta a h*B N) + (x+y)/theta x y +
    Delta a h * entropy x y / (theta x y * delta a h * B N)

theorem Budget.normalized_lower (p : Budget) (hd : 0 < delta a h) (hn : 1 < N)
    (ht : 0 < theta (alpha p.ε) (beta p.b p.q)) :
    ((Delta a h*(B N-B p.m) - loss a h N (alpha p.ε) (beta p.b p.q)) - B N) /
      (delta a h*B N) = 1 - p.scaleLoss a h N := by
  have bn := B_pos hn
  unfold Budget.scaleLoss loss Delta
  dsimp only
  field_simp
  ring

theorem Budget.sharp_of_lower (p : Budget) (ha : 0 < a) (hb : a < 1) (hn : 1 < N)
    (hd : 0 < delta a h) (ht : 0 < theta (alpha p.ε) (beta p.b p.q))
    (noG : Bool) (input : p.lowerAt a h N noG) :
    1 - p.scaleLoss a h N ≤ (p.cost a h N noG - B N)/(delta a h*B N) ∧
    (p.cost a h N noG - B N)/(delta a h*B N) ≤ 1+18*Delta a h/(delta a h*√(B N)) := by
  have up := ATG.scale_estimate hd (B_pos hn) ht
    ((entropy_bound (alpha_nonneg p.he) (beta_nonneg _ _) ht.le).trans B_three)
    (input ht) (upper_bound ha hb (by omega) p.hm p.he p.hs noG)
  refine ⟨?_,up.2⟩
  rw [← p.normalized_lower hd hn ht]
  exact div_le_div_of_nonneg_right (sub_le_sub (input ht) le_rfl) (mul_pos hd (B_pos hn)).le

theorem Budget.sharp_estimate (p : Budget) (ha : 0 < a) (hb : a < 1) (hn : 1 < N)
    (hd : 0 < delta a h) (ht : 0 < theta (alpha p.ε) (beta p.b p.q))
    (P : PlaneSpectrum a h) (hi : Comparison81 P N) (noG : Bool) :
    1 - p.scaleLoss a h N ≤ (p.cost a h N noG - B N)/(delta a h*B N) ∧
    (p.cost a h N noG - B N)/(delta a h*B N) ≤ 1+18*Delta a h/(delta a h*√(B N)) :=
  p.sharp_of_lower ha hb hn hd ht noG (p.lower_three (by omega) ha hb P hi noG)

variable {g : ℕ → ℝ} {p : ℕ → Budget}

theorem beta_limit (p : ℕ → Budget) (hy : Tendsto (fun n => (p n).ratio) atTop (𝓝 0)) :
    Tendsto (fun n => beta (p n).b (p n).q) atTop (𝓝 0) :=
  tendsto_const_nhds.squeeze' hy (Eventually.of_forall (fun _ => beta_nonneg _ _))
    (Eventually.of_forall (fun n => (p n).beta_le))

theorem scale_loss_limit (ha : 0 < a) (hb : a < 1) (hd : 2 ≤ d)
    (hg : Tendsto g atTop (𝓝 0)) (he : Tendsto (fun n => (p n).ε) atTop (𝓝 0))
    (hy : Tendsto (fun n => (p n).ratio) atTop (𝓝 0))
    (hm : Tendsto (fun n => B (p n).m/(delta a (g n)*B (d^n))) atTop (𝓝 0))
    (grow : Tendsto (fun n => delta a (g n)*√(B (d^n))) atTop atTop) :
    Tendsto (fun n => (p n).scaleLoss a (g n) (d^n)) atTop (𝓝 0) := by
  have dp : 0 < d := by omega
  have b := beta_limit p hy
  have den := theta_limit he b
  have Δ : Tendsto (fun n => Delta a (g n)) atTop (𝓝 1) := by
    simpa only [Delta,add_zero,Function.comp_apply] using (((delta_at_zero ha hb).comp hg).const_add 1)
  have big : Tendsto (fun n => delta a (g n)*B (d^n)) atTop atTop := by
    apply (grow.atTop_mul_atTop₀ (tendsto_sqrt_atTop.comp (bits_grow hd))).congr'
    filter_upwards with n
    simp only [Function.comp_apply,mul_assoc,← sq,sq_sqrt (B_nn (Nat.pow_pos dp))]
  have en : Tendsto (fun n => entropy (alpha (p n).ε) (beta (p n).b (p n).q)) atTop (𝓝 0) := by
    have t := ((continuous_negMulLog.continuousAt.tendsto.comp den).add
      (continuous_negMulLog.continuousAt.tendsto.comp (alpha_limit he))).add
      (continuous_negMulLog.continuousAt.tendsto.comp b)
    simpa [Function.comp_def,entropy] using t.div_const (log 2)
  have last := (Δ.mul en).div_atTop (den.pos_mul_atTop zero_lt_one big)
  have all := ((Δ.mul hm).add (((alpha_limit he).add b).div den one_ne_zero)).add last
  simpa only [Pi.div_apply,Budget.scaleLoss,mul_zero,zero_add,add_zero,zero_div,mul_div_assoc,mul_assoc] using all

theorem scale_positions_of_lower (ha : 0 < a) (hb : a < 1) (hd : 2 ≤ d)
    (hg : Tendsto g atTop (𝓝 0)) (p : ℕ → Budget) (noG : Bool)
    (he : Tendsto (fun n => (p n).ε) atTop (𝓝 0))
    (hy : Tendsto (fun n => (p n).ratio) atTop (𝓝 0))
    (hm : Tendsto (fun n => B (p n).m/(delta a (g n)*B (d^n))) atTop (𝓝 0))
    (grow : Tendsto (fun n => delta a (g n)*√(B (d^n))) atTop atTop)
    (external : ∀ᶠ n in atTop, (p n).lowerAt a (g n) (d^n) noG) :
    Tendsto (fun n => ((p n).cost a (g n) (d^n) noG - B (d^n))/(delta a (g n)*B (d^n)))
      atTop (𝓝 1) := by
  have Δ : Tendsto (fun n => Delta a (g n)) atTop (𝓝 1) := by
    simpa only [Delta,add_zero,Function.comp_apply] using (((delta_at_zero ha hb).comp hg).const_add 1)
  have lo := (scale_loss_limit ha hb hd hg he hy hm grow).const_sub 1
  have hi := ((Δ.const_mul 18).div_atTop grow).const_add 1
  rw [sub_zero] at lo
  rw [add_zero] at hi
  have den := theta_limit he (beta_limit p hy)
  have ok : ∀ᶠ n in atTop,
      1 - (p n).scaleLoss a (g n) (d^n) ≤
        ((p n).cost a (g n) (d^n) noG - B (d^n))/(delta a (g n)*B (d^n)) ∧
      ((p n).cost a (g n) (d^n) noG - B (d^n))/(delta a (g n)*B (d^n)) ≤
        1+18*Delta a (g n)/(delta a (g n)*√(B (d^n))) := by
    filter_upwards [eventually_gt_atTop 0,grow.eventually (eventually_gt_atTop 0),
      den.eventually (lt_mem_nhds zero_lt_one),external] with n hn pos ht e
    have dp := pos_of_mul_pos_left pos (sqrt_nonneg _)
    exact (p n).sharp_of_lower ha hb (Nat.one_lt_pow hn.ne' hd) dp ht noG e
  exact lo.squeeze' hi (ok.mono fun _ e => e.1) (ok.mono fun _ e => e.2)

theorem scale_positions (ha : 0 < a) (hb : a < 1) (hd : 2 ≤ d)
    (hg : Tendsto g atTop (𝓝 0)) (p : ℕ → Budget) (noG : Bool)
    (he : Tendsto (fun n => (p n).ε) atTop (𝓝 0))
    (hy : Tendsto (fun n => (p n).ratio) atTop (𝓝 0))
    (hm : Tendsto (fun n => B (p n).m/(delta a (g n)*B (d^n))) atTop (𝓝 0))
    (grow : Tendsto (fun n => delta a (g n)*√(B (d^n))) atTop atTop)
    (external : ∀ᶠ n in atTop, ∃ P : PlaneSpectrum a (g n), Comparison81 P (d^n)) :
    Tendsto (fun n => ((p n).cost a (g n) (d^n) noG - B (d^n))/(delta a (g n)*B (d^n)))
      atTop (𝓝 1) := by
  apply scale_positions_of_lower ha hb hd hg p noG he hy hm grow
  filter_upwards [external] with n en
  obtain ⟨P,input⟩ := en
  exact (p n).lower_three (Nat.one_le_pow _ _ (by omega)) ha hb P input noG
