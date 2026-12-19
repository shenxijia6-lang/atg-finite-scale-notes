import ATG.Endpoint
import ATG.Coefficients

namespace ATG
open Filter Topology Real
noncomputable section

variable {a rate : ℝ} {d q : ℕ} {h r : ℕ → ℝ}

def tensorSequence (a : ℝ) (d q : ℕ) (noG : Bool) (n : ℕ) :=
  F3 a noG (d^n) 1 0 q 0

theorem F3_series_eq (ha : 0 < a) (hb : a < 1) (hd : 2 ≤ d) (q : ℕ) (noG : Bool) :
    tensorSequence a d q noG = repeated a d q noG :=
  F3_repeated ha hb hd q noG

theorem F3_flat_path (hq : 1 ≤ q) (noG : Bool) {n : ℕ} (hn : 0 < n) :
    let h := (2:ℝ)^(-(n:ℝ)/2)/10
    delta (1/2) h ≤ h^2 ∧ h^2 ≤ 1/(40*(2:ℝ)^n) ∧
    J (1/2) 2 (tensorSequence (1/2) 2 q noG) n h = 2 := by
  intro h
  rw [F3_series_eq (by norm_num) (by norm_num) (by decide)]
  refine ⟨?_,?_,flat_path hq noG hn⟩
  · apply (delta_upper (by norm_num) (by norm_num) h).trans
    norm_num
  · have e : h^2 = 1/(100*(2:ℝ)^n) := by
      unfold h
      rw [div_pow, ← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
        show -(n:ℝ)/2*↑(2:ℕ) = -(n:ℝ) by push_cast; ring,
        Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast]
      field_simp
      ring
    rw [e]
    gcongr; norm_num

theorem F3_rising_path (hq : 1 ≤ q) (noG : Bool) :
    Tendsto (fun n : ℕ => J (1/2) 2 (tensorSequence (1/2) 2 q noG) n
      ((n:ℝ)^(-(1:ℝ)/8))) atTop (𝓝 1) := by
  rw [F3_series_eq (by norm_num) (by norm_num) (by decide)]
  exact rising_path hq noG

theorem exponential_heights (ha : 0 < a) (hb : a < 1) (hd : 2 ≤ d)
    (hp : 0 < rate) (hr : Tendsto r atTop (𝓝 0))
    (e : ∀ᶠ n in atTop, delta a (h n) = ((d:ℝ)^n)^(-rate+r n)) :
    Tendsto h atTop (𝓝[≠] 0) := by
  have t := exponential_small hd hp hr e
  have lim : Tendsto (fun n => √((a+2*delta a (h n))^2-a^2)) atTop (𝓝 0) := by
    have l := ((((t.const_mul 2).const_add a).pow 2).sub_const (a^2)).sqrt
    convert l using 2
    rw [show (a + 2 * 0)^2 - a^2 = 0 by ring,Real.sqrt_zero]
  have u (n : ℕ) : |h n| ≤ √((a+2*delta a (h n))^2-a^2) := by
    have v : side a (h n) ≤ a+2*delta a (h n) := by
      unfold delta
      linarith [side_ge (1-a) (h n)]
    have w := pow_le_pow_left₀ (Real.sqrt_nonneg _) v 2
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    rw [Real.sq_sqrt (by positivity)] at w
    linarith
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have lower := lim.neg
    rw [neg_zero] at lower
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le lower lim
      (fun n => (abs_le.mp (u n)).1) (fun n => (abs_le.mp (u n)).2)
  · have pd : 0 < d := by omega
    filter_upwards [e] with n en
    change h n ≠ 0
    have p : 0 < delta a (h n) := by rw [en]; positivity
    intro e₀; rw [e₀,delta_zero ha hb] at p; exact lt_irrefl _ p

theorem F3_exponential (ha : 0 < a) (hb : a < 1) (hd : 2 ≤ d) (hq : 1 ≤ q)
    (hp : 0 < rate) (hr : Tendsto r atTop (𝓝 0))
    (e : ∀ᶠ n in atTop, delta a (h n) = ((d:ℝ)^n)^(-rate+r n)) (noG : Bool) :
    let j := fun n => J a d (tensorSequence a d q noG) n (h n)
    Tendsto h atTop (𝓝[≠] 0) ∧
    (1+min 1 rate ≤ liminf j atTop ∧ liminf j atTop ≤ limsup j atTop ∧
      limsup j atTop ≤ 2) ∧ ¬ Tendsto j atTop (𝓝 1) := by
  rw [F3_series_eq ha hb hd]
  intro j
  have bounds := exponential_bounds ha hb hd hq hp hr e noG
  refine ⟨exponential_heights ha hb hd hp hr e,bounds,?_⟩
  intro lim
  have u : 1 + min 1 rate ≤ (1:ℝ) := bounds.1.trans lim.liminf_eq.le
  linarith [lt_min zero_lt_one hp]

theorem F3_sufficient {w : ℕ → ℝ} {X Y Z : ℕ → ℕ}
    (ha : 0 < a) (hb : a < 1) (hd : 2 ≤ d) (hq : 1 ≤ q)
    (hp : 0 < rate) (hl : rate < 1)
    (hr : Tendsto r atTop (𝓝 0)) (hw : Tendsto w atTop (𝓝 0))
    (e : ∀ᶠ n in atTop, delta a (h n) = ((d:ℝ)^n)^(-rate+r n))
    (dims : ∀ᶠ n in atTop, 0 < X n ∧ 0 < Y n ∧ 0 < Z n ∧
      ∃ t : Maps3 (d^n) (X n) (Y n) (Z n), t.output = shared3 (d^n))
    (width : ∀ᶠ n in atTop, rho (d^n) (Z n) = ((d:ℝ)^n)^(-rate+w n))
    (extra : Tendsto (fun n => (gap (d^n) (X n) (Z n) + gap (d^n) (Y n) (Z n)) /
      (delta a (h n)*B (d^n))) atTop (𝓝 0)) :
    Tendsto (fun n => J a d (tensorSequence a d q true) n (h n)) atTop (𝓝 (1+rate)) := by
  rw [F3_series_eq ha hb hd]
  apply sufficient_condition ha hb hd hq hp hl hr hw e _ width extra
  filter_upwards [dims] with n hn
  obtain ⟨x,y,z,t,et⟩ := hn
  exact ⟨x,y,z,t.rows,t.exact_iff.mp et⟩

theorem equal_width_obstruction (hd : 2 ≤ d) (hp : 0 < rate)
    (hr : Tendsto r atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ z : ℕ, 0 < z → ∀ t : Maps3 (d^n) z z z, t.output = shared3 (d^n) →
      ((d:ℝ)^n)^(-rate+r n) < 1 ∧ 1 ≤ rho (d^n) z := by
  filter_upwards [eventually_gt_atTop 0,hr.eventually (gt_mem_nhds hp)] with n hn e
  intro z hz t et
  have dp : 0 < d := by omega
  have h : (1:ℝ) < (d:ℝ)^n := by exact_mod_cast Nat.one_lt_pow hn.ne' hd
  exact ⟨Real.rpow_lt_one_of_one_lt_of_neg h (by linarith),
    equal_width (Nat.pow_pos dp) hz (t.exact_iff.mp et)⟩

theorem F3_coefficients (ha : 0 < a) (hb : a < 1) (hd : 2 ≤ d) (hq : 1 ≤ q) (noG : Bool) :
    let F := tensorSequence a d q noG
    let f := fun n h => F n h / B (d^n)
    let g := fun n h => (f n h - 1)/h^2
    (∀ h, Tendsto (fun n => f n h) atTop (𝓝 (Delta a h))) ∧
    (∀ h : ℝ, h ≠ 0 → Tendsto (fun n => g n h) atTop (𝓝 (delta a h/h^2))) ∧
    (∀ n : ℕ, 0 < n → Tendsto (f n) (𝓝[≠] 0) (𝓝 1) ∧
      Tendsto (g n) (𝓝[≠] 0) (𝓝 (1/(2*a*(1-a))))) ∧
    (Tendsto (fun h => limUnder atTop (fun n => f n h)) (𝓝[≠] (0:ℝ)) (𝓝 1) ∧
      Tendsto (fun n => limUnder (𝓝[≠] (0:ℝ)) (f n)) atTop (𝓝 1)) ∧
    (Tendsto (fun h => limUnder atTop (fun n => g n h)) (𝓝[≠] (0:ℝ)) (𝓝 (1/(4*a*(1-a)))) ∧
      Tendsto (fun n => limUnder (𝓝[≠] (0:ℝ)) (g n)) atTop (𝓝 (1/(2*a*(1-a)))) ) := by
  rw [F3_series_eq ha hb hd]
  intro F f g
  have b := repeated_bounds ha hb hd hq noG
  have eq (n : ℕ) (hn : 0 < n) (h : ℝ) (hh : h ≠ 0) :
      f n h = 1 + J a d F n h * delta a h := by
    have p := delta_pos ha hb hh
    have k := B_pos (Nat.one_lt_pow hn.ne' b.hd)
    unfold f F J
    rw [b.base hn]; field_simp; ring
  have l (h : ℝ) : Tendsto (fun n => f n h) atTop (𝓝 (Delta a h)) := by
    by_cases h₀ : h = 0
    · subst h
      rw [Delta,delta_zero ha hb,add_zero]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop 0] with n hn
      unfold f F
      rw [b.base hn,div_self (B_pos (Nat.one_lt_pow hn.ne' hd)).ne']
    · have t := ((b.scale h₀).mul_const (delta a h)).const_add 1
      rw [one_mul] at t
      apply t.congr'
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact (eq n hn h h₀).symm
  refine ⟨l,?_,?_,per_bit_limits ha hb hd hq noG,quadratic_limits ha hb hd hq noG⟩
  · intro h _
    have v := ((l h).sub_const 1).div_const (h^2)
    rw [Delta,add_sub_cancel_left] at v
    exact v
  · intro n hn
    constructor
    · have t := (((delta_at_zero ha hb).mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ))).const_mul 2).const_add 1
      rw [mul_zero,add_zero] at t
      apply t.congr'
      filter_upwards [b.flat hn,self_mem_nhdsWithin] with h ht hh
      rw [eq n hn h hh,show J a d F n h = 2 from ht]
    · have p := sub_pos.mpr hb
      have t := (delta_coeff ha hb).const_mul 2
      rw [show 2*(1/(4*a*(1-a))) = 1/(2*a*(1-a)) by field_simp; norm_num] at t
      apply t.congr'
      filter_upwards [b.flat hn,self_mem_nhdsWithin] with h ht hh
      unfold g
      rw [eq n hn h hh,show J a d F n h = 2 from ht]
      ring
