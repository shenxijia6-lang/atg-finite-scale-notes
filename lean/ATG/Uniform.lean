import ATG.UniformBound

namespace ATG
open Real Filter Topology
noncomputable section

variable {E Y M : ℕ → ℝ} {d : ℕ} {H : ℝ}

theorem alpha_limit (he : Tendsto E atTop (𝓝 0)) :
    Tendsto (fun n => alpha (E n)) atTop (𝓝 0) := by
  unfold alpha bits
  simpa using (((he.const_mul 3).const_add 1).log (by norm_num)).div_const (log 2)

theorem theta_limit (he : Tendsto E atTop (𝓝 0)) (hy : Tendsto Y atTop (𝓝 0)) :
    Tendsto (fun n => theta (alpha (E n)) (Y n)) atTop (𝓝 1) := by
  simpa only [sub_zero,theta] using (((alpha_limit he).const_sub 1).sub hy)

theorem envelope_limit (hd : 2 ≤ d) (H : ℝ)
    (he : Tendsto E atTop (𝓝 0)) (hy : Tendsto Y atTop (𝓝 0))
    (hm : Tendsto (fun n : ℕ => M n/n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => envelope H (B (d^n)) (M n) (alpha (E n)) (Y n)/n) atTop (𝓝 0) := by
  have p := theta_limit he hy
  have g := (tendsto_const_nhds (x := (2:ℝ))).div_atTop tendsto_natCast_atTop_atTop
  have t := ((((alpha_limit he).add hy).mul_const (B d)).add g).div p one_ne_zero
  have u := (tendsto_const_nhds (x := 18*B d)).div_atTop (tendsto_sqrt_atTop.comp (bits_grow hd))
  have v := ((hm.add t).add u).const_mul (1+H)
  simp only [zero_add,zero_mul,div_one,mul_zero] at v
  apply v.congr'
  filter_upwards [eventually_gt_atTop 0,p.eventually (lt_mem_nhds zero_lt_one)] with n hn hp
  have n0 : (0:ℝ) < n := by positivity
  have t0 := B_pos (Nat.one_lt_pow hn.ne' (show 1 < d from hd))
  have a : 18*B d / √(B (d^n)) = 18*√(B (d^n))/n := by
    field_simp
    rw [sq_sqrt t0.le,B_pow]
    ring
  simp only [Pi.div_apply,Function.comp_apply,envelope,a]
  conv_rhs => rw [mul_div_assoc,add_div,add_div]
  have k : (((alpha (E n)+Y n)*B (d^n)+2)/theta (alpha (E n)) (Y n))/(n:ℝ) =
      ((alpha (E n)+Y n)*B d+2/n)/theta (alpha (E n)) (Y n) := by
    rw [B_pow]
    field_simp
  rw [k]

def errors (d : ℕ) (H : ℝ) (p : ℕ → ℝ → ℝ → Budget) (noG : Bool) (n : ℕ) :=
  {x : ℝ | ∃ a h : ℝ, 0 < a ∧ a < 1 ∧ |h| ≤ H ∧
    x = |(p n a h).cost a h (d^n) noG / n - Delta a h*B d|}

-- Uniform bounds E, Y, M may be chosen independently of position.
theorem uniform_variable (hd : 2 ≤ d) (hH : 0 ≤ H) (p : ℕ → ℝ → ℝ → Budget) (noG : Bool)
    (he : Tendsto E atTop (𝓝 0)) (hy : Tendsto Y atTop (𝓝 0))
    (hm : Tendsto (fun n : ℕ => M n/n) atTop (𝓝 0))
    (hyp : ∀ᶠ n in atTop, ∀ a h : ℝ, 0 < a → a < 1 → |h| ≤ H →
      (p n a h).ε ≤ E n ∧ (p n a h).ratio ≤ Y n ∧ B (p n a h).m ≤ M n)
    (P : ∀ a h : ℝ, 0 < a → a < 1 → PlaneSpectrum a h)
    (external : ∀ᶠ n in atTop, ∀ a h : ℝ, ∀ ha : 0 < a, ∀ hb : a < 1, |h| ≤ H →
      Comparison81 (P a h ha hb) (d^n)) :
    Tendsto (fun n => sSup (errors d H p noG n)) atTop (𝓝 0) := by
  have dp : 0 < d := by omega
  have hne (n) : (errors d H p noG n).Nonempty :=
    ⟨_,1/2,0,by norm_num,by norm_num,by simpa using hH,rfl⟩
  have u : ∀ᶠ n in atTop, ∀ x ∈ errors d H p noG n,
      x ≤ envelope H (B (d^n)) (M n) (alpha (E n)) (Y n)/n := by
    filter_upwards [hyp,external,eventually_gt_atTop 0,(theta_limit he hy).eventually
      (lt_mem_nhds zero_lt_one)] with n g input hn ht
    rintro _ ⟨a,h,ha,hb,hh,rfl⟩
    obtain ⟨a1,a2,a3⟩ := g a h ha hb hh
    have l := (p n a h).uniform_bound (Nat.pow_pos dp) ha hb hh a1 a2 a3 ht (P a h ha hb)
      (input a h ha hb hh) noG
    have nz : (0:ℝ) < n := by positivity
    have e : Delta a h * B d = Delta a h * B (d^n)/n := by rw [B_pow]; field_simp
    rw [e,← sub_div,abs_div,abs_of_pos nz]
    exact div_le_div_of_nonneg_right l nz.le
  apply tendsto_const_nhds.squeeze' (envelope_limit hd H he hy hm)
  · filter_upwards [u] with n hu
    obtain ⟨x,hx⟩ := hne n
    apply le_trans _ (le_csSup (show BddAbove (errors d H p noG n) from ⟨_,hu⟩) hx)
    obtain ⟨a,h,_,_,_,rfl⟩ := hx
    exact abs_nonneg _
  · filter_upwards [u] with n hu
    exact csSup_le (hne n) hu

theorem uniform_cost (hd : 2 ≤ d) (hH : 0 ≤ H) (p : ℕ → Budget) (noG : Bool)
    (he : Tendsto (fun n => (p n).ε) atTop (𝓝 0))
    (hy : Tendsto (fun n => (p n).ratio) atTop (𝓝 0))
    (hm : Tendsto (fun n : ℕ => B (p n).m/n) atTop (𝓝 0))
    (P : ∀ a h : ℝ, 0 < a → a < 1 → PlaneSpectrum a h)
    (external : ∀ᶠ n in atTop, ∀ a h : ℝ, ∀ ha : 0 < a, ∀ hb : a < 1, |h| ≤ H →
      Comparison81 (P a h ha hb) (d^n)) :
    Tendsto (fun n => sSup (errors d H (fun n _ _ => p n) noG n)) atTop (𝓝 0) := by
  exact uniform_variable (M := fun n => B (p n).m) hd hH _ noG he hy hm
    (Eventually.of_forall (fun _ _ _ _ _ _ => ⟨le_rfl,le_rfl,le_rfl⟩)) P external
