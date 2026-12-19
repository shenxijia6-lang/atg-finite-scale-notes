import ATG.Paths

namespace ATG
open Real Filter Topology
noncomputable section
variable {a ε : ℝ} {N m q d : ℕ}

def effective (N m : ℕ) (ε : ℝ) := block (retain N 0 ε) m

theorem effective_size (hn : 0 < N) (hm : 0 < m) (he : 0 ≤ ε) (hs : ε < 1) :
    0 < effective N m ε ∧ effective N m ε ≤ N :=
  let t := omitted he hs hn
  let l := block_cover t.1 hm
  ⟨l.1,l.2.2.trans t.2.1⟩

theorem effective_loss (hn : 0 < N) (hm : 0 < m) (he : 0 ≤ ε) (hs : ε ≤ 1/2) :
    B N ≤ 1+B m+B (effective N m ε) := by
  have h := hs.trans_lt (by norm_num : (1:ℝ)/2 < 1)
  have t := omitted he h hn
  have c := block_cover t.1 hm
  have e : N ≤ 2*retain N 0 ε := by
    have l := t.2.2
    rw [Nat.cast_sub t.2.1] at l
    have a : (N:ℝ) ≤ 2*↑(retain N 0 ε) := by
      nlinarith [mul_le_mul_of_nonneg_right (show ε^2 ≤ 1/2 by nlinarith)
        (Nat.cast_nonneg (α := ℝ) N)]
    exact_mod_cast a
  have f := B_mono hn (e.trans (Nat.mul_le_mul_left 2 c.2.1))
  rw [B_mul (by decide) (Nat.mul_pos hm c.1),B_mul hm c.1, B_two,← add_assoc] at f
  exact f

theorem effective_zero (ha : 0 < a) (hb : a < 1) (hn : 0 < N) (hm : 0 < m)
    (hq : 1 ≤ q) (he : 0 ≤ ε) (hs : ε < 1) (noG : Bool) :
    triMin a noG N m 0 q ε 0 = B (effective N m ε) := by
  have w := triangle_finite ha hb hn hm hq he hs (omitted he hs hn).1 0 noG
  have mp : 0 < mu a := lt_min ha (sub_pos.mpr hb)
  have e := w.2.2 rfl (by rw [delta_zero ha hb]; positivity)
  simpa only [delta_zero ha hb,mul_zero,add_zero,one_mul,effective] using e

def response (a : ℝ) (noG : Bool) (N m q : ℕ) (ε h : ℝ) :=
  (triMin a noG N m 0 q ε h - triMin a noG N m 0 q ε 0)/(delta a h*B (effective N m ε))

theorem effective_flat (ha : 0 < a) (hb : a < 1) (hn : 0 < N) (hm : 0 < m)
    (hq : 1 ≤ q) (he : 0 ≤ ε) (hs : ε < 1) (noG : Bool)
    (hk : 0 < B (effective N m ε)) :
    ∀ᶠ h in 𝓝[≠] 0, response a noG N m q ε h = 2 := by
  have mp : 0 < mu a := lt_min ha (sub_pos.mpr hb)
  have kp := (effective_size hn hm he hs).1
  have t := (delta_at_zero ha hb).eventually (gt_mem_nhds
    (by positivity : (0:ℝ) < mu a/(20*effective N m ε)))
  filter_upwards [t.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with h small hh
  have p := delta_pos ha hb (show h ≠ 0 from hh)
  have g := (triangle_finite ha hb hn hm hq he hs (omitted he hs hn).1 h noG).2.2 rfl small.le
  unfold response
  rw [effective_zero ha hb hn hm hq he hs,g]
  apply (div_eq_iff (mul_pos p hk).ne').mpr
  unfold effective
  ring

theorem effective_estimate (ha : 0 < a) (hb : a < 1) (hn : 0 < N) (hm : 0 < m)
    (hq : 1 ≤ q) (he : 0 ≤ ε) (hs : ε < 1) (noG : Bool) (hk : 0 < B (effective N m ε))
    {h : ℝ} (hh : h ≠ 0) :
    1 ≤ response a noG N m q ε h ∧
      response a noG N m q ε h ≤ 1+18*(1+delta a h)/(delta a h*√(B (effective N m ε))) := by
  have w := normalized_estimate (delta_pos ha hb hh) hk
    (triangle_finite ha hb hn hm hq he hs (omitted he hs hn).1 h noG).1
    (triangle_upper ha hb hn hm he hs h noG)
  unfold response
  rw [effective_zero ha hb hn hm hq he hs]
  exact ⟨w.1,w.2.2⟩

variable {terms precision : ℕ → ℕ} {err : ℕ → ℝ}

theorem effective_ratio_eventual (hd : 2 ≤ d) (hm : ∀ᶠ n in atTop, 1 ≤ terms n) (he : ∀ᶠ n in atTop, 0 ≤ err n)
    (ts : Tendsto err atTop (𝓝 0))
    (tm : Tendsto (fun n : ℕ => B (terms n)/(n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => B (effective (d^n) (terms n) (err n)) / B (d^n)) atTop (𝓝 1) := by
  have dp : 0 < d := by omega
  have u := (tendsto_const_nhds (x := (1:ℝ))).div_atTop (bits_grow hd)
  have w := tm.div_const (B d)
  have g := (u.add w).const_sub 1
  rw [zero_div,add_zero,sub_zero] at g
  apply g.squeeze' tendsto_const_nhds
  · filter_upwards [hm,he,eventually_gt_atTop 0,ts.eventually (gt_mem_nhds
      (by norm_num : (0:ℝ) < 1/2))] with n hm' he' hn le
    have p := B_pos (Nat.one_lt_pow hn.ne' (show 1 < d from hd))
    rw [div_div,← B_pow,← add_div, le_div_iff₀ p,sub_mul,div_mul_cancel₀ _ p.ne']
    linarith [effective_loss (Nat.pow_pos (n := n) dp) hm' he' le.le]
  · filter_upwards [hm,he,eventually_gt_atTop 0,ts.eventually (gt_mem_nhds zero_lt_one)] with n hm' he' hn le
    have p := B_pos (Nat.one_lt_pow hn.ne' (show 1 < d from hd))
    have es := effective_size (Nat.pow_pos (n := n) dp) hm' he' le
    exact (div_le_one p).mpr (B_mono es.1 es.2)

theorem effective_ratio (hd : 2 ≤ d) (hm : ∀ n, 1 ≤ terms n) (he : ∀ n, 0 ≤ err n)
    (ts : Tendsto err atTop (𝓝 0))
    (tm : Tendsto (fun n : ℕ => B (terms n)/(n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => B (effective (d^n) (terms n) (err n)) / B (d^n)) atTop (𝓝 1) := by
  exact effective_ratio_eventual hd (Eventually.of_forall hm) (Eventually.of_forall he) ts tm

theorem effective_limits (ha : 0 < a) (hb : a < 1) (hd : 2 ≤ d) (noG : Bool)
    (hm : ∀ n, 1 ≤ terms n) (hq : ∀ n, 1 ≤ precision n)
    (he : ∀ n, 0 ≤ err n) (hs : ∀ n, err n < 1)
    (ts : Tendsto err atTop (𝓝 0))
    (tm : Tendsto (fun n : ℕ => B (terms n)/(n:ℝ)) atTop (𝓝 0)) :
    let f := fun n => response a noG (d^n) (terms n) (precision n) (err n)
    Tendsto (fun h => limUnder atTop (fun n => f n h)) (𝓝[≠] (0:ℝ)) (𝓝 1) ∧
    Tendsto (fun n => limUnder (𝓝[≠] (0:ℝ)) (f n)) atTop (𝓝 2) := by
  intro f
  have dp : 0 < d := by omega
  have t : Tendsto (fun n => B (effective (d^n) (terms n) (err n))) atTop atTop := by
    apply ((effective_ratio hd hm he ts tm).pos_mul_atTop zero_lt_one (bits_grow hd)).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ (B_pos (Nat.one_lt_pow hn.ne' (show 1 < d from hd))).ne'
  constructor
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    change h ≠ 0 at hh
    have p := delta_pos ha hb hh
    have e := ((tendsto_const_nhds (x := 18*(1+delta a h))).div_atTop
      ((tendsto_sqrt_atTop.comp t).const_mul_atTop p)).const_add 1
    rw [add_zero] at e
    have w : Tendsto (fun n => f n h) atTop (𝓝 1) := by
      apply tendsto_const_nhds.squeeze' e
      · filter_upwards [t.eventually (eventually_gt_atTop 0)] with n hn
        exact (effective_estimate ha hb (Nat.pow_pos dp) (hm n) (hq n) (he n) (hs n) noG hn hh).1
      · filter_upwards [t.eventually (eventually_gt_atTop 0)] with n hn
        exact (effective_estimate ha hb (Nat.pow_pos dp) (hm n) (hq n) (he n) (hs n) noG hn hh).2
    exact w.limUnder_eq.symm
  · apply tendsto_const_nhds.congr'
    filter_upwards [t.eventually (eventually_gt_atTop 0)] with n hn
    have v : Tendsto (f n) (𝓝[≠] 0) (𝓝 2) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [effective_flat ha hb (Nat.pow_pos dp) (hm n) (hq n) (he n) (hs n) noG hn]
        with h e
      exact e.symm
    exact v.limUnder_eq.symm
