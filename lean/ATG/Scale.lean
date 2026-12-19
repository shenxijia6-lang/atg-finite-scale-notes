import ATG.Uniform

namespace ATG
open Real Filter Topology
noncomputable section

variable {a h : ℝ} {N d : ℕ}

theorem scale_estimate {F T D M A H t : ℝ} (hd : 0 < D) (ht : 0 < T) (ht' : 0 < t)
    (eh : H ≤ 2)
    (lo : (1+D)*(T-M) - (A*(D*T)+(1+D)*H)/t ≤ F)
    (hi : F ≤ (1+D)*(T+18*√T)) :
    1-((1+D)*(M/(D*T)) + (A+(1+D)*(2/(D*T)))/t) ≤ (F-T)/(D*T) ∧
    (F-T)/(D*T) ≤ 1+18*(1+D)/(D*√T) := by
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have e : (1-((1+D)*(M/(D*T)) + (A+(1+D)*(2/(D*T)))/t))*(D*T) =
        (1+D)*(T-M) - (A*(D*T)+(1+D)*2)/t - T := by
      field_simp
      ring
    rw [e]
    have h := div_le_div_of_nonneg_right
      (add_le_add_right (mul_le_mul_of_nonneg_left eh (by positivity : 0 ≤ 1+D)) (A*(D*T))) ht'.le
    linarith
  · rw [div_le_iff₀ (by positivity),add_mul,one_mul]
    have e : 18*(1+D)/(D*√T)*(D*T) = 18*(1+D)*√T := by
      field_simp
      rw [sq_sqrt ht.le]
    rw [e]; linarith

theorem Budget.scale_estimate (p : Budget) (ha : 0 < a) (hb : a < 1) (hn : 1 < N)
    (hh : h ≠ 0) (ht : 0 < theta (alpha p.ε) (beta p.b p.q))
    (P : PlaneSpectrum a h) (hi : Comparison81 P N)
    (noG : Bool) :
    1-(Delta a h*(B p.m/(delta a h*B N)) +
      (alpha p.ε+beta p.b p.q+Delta a h*(2/(delta a h*B N)))/theta (alpha p.ε) (beta p.b p.q)) ≤
        (p.cost a h N noG - B N)/(delta a h*B N) ∧
    (p.cost a h N noG - B N)/(delta a h*B N) ≤ 1+18*Delta a h/(delta a h*√(B N)) :=
  ATG.scale_estimate (delta_pos ha hb hh) (B_pos hn) ht
    ((entropy_bound (alpha_nonneg p.he) (beta_nonneg _ _) ht.le).trans B_three)
    (F3_lower ha hb (by omega) p.hm p.hq p.he p.hs noG ht P hi)
    (upper_bound ha hb (by omega) p.hm p.he p.hs noG)

theorem scale_limit (ha : 0 < a) (hb : a < 1) (hd : 2 ≤ d)
    {g : ℕ → ℝ} (hg : Tendsto g atTop (𝓝[≠] 0)) (p : ℕ → Budget) (noG : Bool)
    (he : Tendsto (fun n => (p n).ε) atTop (𝓝 0))
    (hy : Tendsto (fun n => (p n).ratio) atTop (𝓝 0))
    (hm : Tendsto (fun n => B (p n).m/(delta a (g n)*B (d^n))) atTop (𝓝 0))
    (grow : Tendsto (fun n => delta a (g n)*√(B (d^n))) atTop atTop)
    (P : ∀ n, PlaneSpectrum a (g n))
    (external : ∀ᶠ n in atTop, Comparison81 (P n) (d^n)) :
    Tendsto (fun n => ((p n).cost a (g n) (d^n) noG - B (d^n))/(delta a (g n)*B (d^n)))
      atTop (𝓝 1) := by
  have dp : 0 < d := by omega
  have t : Tendsto (fun n => beta (p n).b (p n).q) atTop (𝓝 0) :=
    tendsto_const_nhds.squeeze' hy (Eventually.of_forall (fun _ => beta_nonneg _ _))
      (Eventually.of_forall (fun n => (p n).beta_le))
  have den := theta_limit he t
  have Δ : Tendsto (fun n => Delta a (g n)) atTop (𝓝 1) := by
    simpa only [Delta,add_zero,Function.comp_apply] using
      (((delta_at_zero ha hb).comp (tendsto_nhdsWithin_iff.mp hg).1).const_add 1)
  have big : Tendsto (fun n => delta a (g n)*B (d^n)) atTop atTop := by
    apply (grow.atTop_mul_atTop₀ (tendsto_sqrt_atTop.comp (bits_grow hd))).congr'
    filter_upwards with n
    simp only [Function.comp_apply,mul_assoc,← sq,sq_sqrt (B_nn (Nat.pow_pos dp))]
  have z := (tendsto_const_nhds (x := (2:ℝ))).div_atTop big
  have lo := ((Δ.mul hm).add ((((alpha_limit he).add t).add (Δ.mul z)).div den one_ne_zero)).const_sub 1
  have hi := ((Δ.const_mul 18).div_atTop grow).const_add 1
  simp only [mul_zero,div_one,sub_zero,add_zero] at lo hi
  apply lo.squeeze' hi
  · filter_upwards [eventually_gt_atTop 0, (tendsto_nhdsWithin_iff.mp hg).2,
      den.eventually (lt_mem_nhds zero_lt_one),external] with n hn hne ht inp
    exact ((p n).scale_estimate ha hb (Nat.one_lt_pow hn.ne' hd) hne ht (P n) inp noG).1
  · filter_upwards [eventually_gt_atTop 0, (tendsto_nhdsWithin_iff.mp hg).2,
      den.eventually (lt_mem_nhds zero_lt_one),external] with n hn hne ht inp
    exact ((p n).scale_estimate ha hb (Nat.one_lt_pow hn.ne' hd) hne ht (P n) inp noG).2
