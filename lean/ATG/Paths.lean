import ATG.Counterexample
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace ATG
open Real Filter Topology
noncomputable section

variable {a : ℝ} {d q n : ℕ} {noG : Bool}

theorem bits_grow (hd : 2 ≤ d) : Tendsto (fun n : ℕ => B (d^n)) atTop atTop := by
  simp_rw [B_pow]
  exact tendsto_natCast_atTop_atTop.atTop_mul_const (B_pos hd)

theorem delta_at_zero (ha : 0 < a) (hb : a < 1) :
    Tendsto (delta a) (𝓝 0) (𝓝 0) := by
  have t : ContinuousAt (delta a) 0 := by unfold delta side; fun_prop
  simpa only [delta_zero ha hb] using t.tendsto

theorem normalized_estimate {D T F : ℝ} (hd : 0 < D) (ht : 0 < T)
    (lo : (1+D)*T ≤ F)
    (hi : F ≤ min ((1+2*D)*T) ((1+D)*(T+18*√T))) :
    1 ≤ (F-T)/(D*T) ∧ (F-T)/(D*T) ≤ 2 ∧
    (F-T)/(D*T) ≤ 1+18*(1+D)/(D*√T) := by
  obtain ⟨h1,h2⟩ := le_min_iff.mp hi
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  have e : 18*(1+D)/(D*√T)*(D*T) = 18*(1+D)*√T := by
    field_simp
    rw [sq_sqrt ht.le]
  rw [add_mul, e]
  exact ⟨by linarith, by linarith, by linarith⟩

theorem Bounds.estimates {F : ℕ → ℝ → ℝ} (b : Bounds a d F) (hn : 0 < n)
    {h : ℝ} (hh : h ≠ 0) :
    1 ≤ J a d F n h ∧ J a d F n h ≤ 2 ∧
    J a d F n h ≤ 1+18*(1+delta a h)/(delta a h*√(B (d^n))) := by
  obtain ⟨x,y,z,c,l⟩ := (b.cert n hn h).witness
  unfold J
  rw [b.base hn]
  exact normalized_estimate (delta_pos b.ha b.hb hh) (B_pos (Nat.one_lt_pow hn.ne' b.hd))
    ((c.lower b.ha b.hb h).trans l) (le_min (b.cert n hn h).tree (b.extract n hn h))

theorem flat_path (hq : 1 ≤ q) (noG : Bool) (hn : 0 < n) :
    let h := (2:ℝ)^(-(n:ℝ)/2)/10
    J (1/2) 2 (repeated (1/2) 2 q noG) n h = 2 := by
  intro h
  have b := repeated_bounds (a := 1/2) (d := 2) (by norm_num) (by norm_num) (by decide) hq noG
  have hh : 0 < h := by unfold h; positivity
  have e : h^2 = 1/(100*(2:ℝ)^n) := by
    unfold h
    rw [div_pow, ← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      show -(n:ℝ)/2*↑(2:ℕ) = -(n:ℝ) by push_cast; ring,
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast]
    field_simp
    ring
  have small : delta (1/2) h ≤ mu (1/2)/(20*↑(2^n : ℕ)) := by
    apply (delta_upper (by norm_num) (by norm_num) h).trans
    rw [e,mu,show 1-(1:ℝ)/2 = 1/2 by norm_num,min_self]
    push_cast
    field_simp
    norm_num
  have p := delta_pos b.ha b.hb hh.ne'
  have t := B_pos (Nat.one_lt_pow hn.ne' b.hd)
  unfold J
  rw [b.base hn, (b.cert n hn h).exactTree b.ha b.hb small]
  apply (div_eq_iff (by positivity : delta (1/2) h * B (2^n) ≠ 0)).mpr
  ring

theorem delta_height_iff (ha : 0 < a) (hb : a < 1) (hd : 2 ≤ d)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[≠] 0)) :
    Tendsto (fun n => delta a (h n)*√(B (d^n))) atTop atTop ↔
    Tendsto (fun n => |h n| *(n:ℝ)^((1:ℝ)/4)) atTop atTop := by
  let X := fun n => |h n| *(n:ℝ)^((1:ℝ)/4)
  let Z := fun n => delta a (h n)*√(B (d^n))
  let C := fun n => delta a (h n)/(h n)^2 * √(B d)
  have hp := sub_pos.mpr hb
  have dp := B_pos hd
  have cp : 0 < 1/(4*a*(1-a))*√(B d) := by positivity
  have ct : Tendsto C atTop (𝓝 (1/(4*a*(1-a))*√(B d))) :=
    ((delta_coeff ha hb).comp hh).mul_const _
  have eq : Z =ᶠ[atTop] fun n => C n * X n ^ 2 := by
    filter_upwards [(tendsto_nhdsWithin_iff.mp hh).2] with n hn
    change h n ≠ 0 at hn
    unfold Z C X
    rw [B_pow,sqrt_mul (by positivity),mul_pow,sq_abs,
      ← rpow_mul_natCast (by positivity : (0:ℝ) ≤ n),
      show (1:ℝ)/4 * ↑(2:ℕ) = 1/2 by norm_num,← sqrt_eq_rpow]
    field_simp
  constructor
  · intro hz
    have t := (ct.inv₀ cp.ne').pos_mul_atTop (inv_pos.mpr cp) (show Tendsto Z atTop atTop from hz)
    apply (tendsto_sqrt_atTop.comp t).congr'
    filter_upwards [eq, ct.eventually (lt_mem_nhds cp)] with n he hc
    change √((C n)⁻¹ * Z n) = X n
    rw [he,inv_mul_cancel_left₀ (ne_of_gt hc),sqrt_sq (by unfold X; positivity)]
  · intro hx
    exact (ct.pos_mul_atTop cp (show Tendsto (fun n => X n ^ 2) atTop atTop by
      simp_rw [sq]; exact hx.atTop_mul_atTop₀ hx)).congr' eq.symm

/-- Specialization of the squeeze in (2) to zero error, one term.
Here (6a) gives the lower side directly. -/
theorem Bounds.scale_varying {F : ℕ → ℝ → ℝ} (b : Bounds a d F) {h : ℕ → ℝ}
    (hh : Tendsto h atTop (𝓝 0))
    (grow : Tendsto (fun n => delta a (h n)*√(B (d^n))) atTop atTop) :
    Tendsto (fun n => J a d F n (h n)) atTop (𝓝 1) := by
  have t := (delta_at_zero b.ha b.hb).comp hh
  have z := ((tendsto_const_nhds (x := (18:ℝ))).mul (t.const_add 1)).div_atTop grow
  have up := z.const_add 1
  rw [add_zero] at up
  have ok : ∀ᶠ n in atTop, 0 < n ∧ h n ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0,grow.eventually (eventually_gt_atTop 0)] with n hn hpos
    refine ⟨hn,fun e => ?_⟩
    rw [e,delta_zero b.ha b.hb,zero_mul] at hpos
    exact lt_irrefl _ hpos
  exact tendsto_const_nhds.squeeze' up
    (ok.mono fun _ h => (b.estimates h.1 h.2).1)
    (ok.mono fun _ h => (b.estimates h.1 h.2).2.2)

theorem rising_path (hq : 1 ≤ q) (noG : Bool) :
    Tendsto (fun n : ℕ => J (1/2) 2 (repeated (1/2) 2 q noG) n
      ((n:ℝ)^(-(1:ℝ)/8))) atTop (𝓝 1) := by
  let h := fun n : ℕ => (n:ℝ)^(-(1:ℝ)/8)
  have hn (n : ℕ) (h0 : 0 < n) : h n ≠ 0 := by unfold h; positivity
  have hh : Tendsto h atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,(eventually_gt_atTop 0).mono fun n p => hn n p⟩
    unfold h
    rw [neg_div]
    exact (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/8)).comp tendsto_natCast_atTop_atTop
  have b := repeated_bounds (a := 1/2) (d := 2) (by norm_num) (by norm_num) (by decide) hq noG
  have g : Tendsto (fun n => delta (1/2) (h n)*√(B (2^n))) atTop atTop := by
    rw [delta_height_iff b.ha b.hb b.hd hh]
    apply ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).comp
      tendsto_natCast_atTop_atTop).congr'
    filter_upwards [eventually_gt_atTop 0] with n p
    unfold h
    rw [abs_of_nonneg (by positivity),← rpow_add (by positivity : (0:ℝ) < n),
      show -(1:ℝ)/8+1/4 = 1/8 by norm_num]
    rfl
  exact b.scale_varying (tendsto_nhdsWithin_iff.mp hh).1 g
