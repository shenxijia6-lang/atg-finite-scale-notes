import ATG.UniformDomain
import ATG.ExactModels
import ATG.Paths

/-! The specializations of (1) and (2) used in §5 have an elementary
lower bound from (6a), with no spectral input. -/
namespace ATG
open Real Filter Topology
noncomputable section

variable {H a : ℝ} {d q n : ℕ}

theorem uniform_one_estimate (hd : 2 ≤ d) (hn : 0 < n) (hq : 1 ≤ q) (noG : Bool)
    (x : Strip H) :
    let F := F3 x.a noG (d^n) 1 0 q 0 x.h
    |F / n - Delta x.a x.h * B d| ≤ 18 * (1+H) * B d / √(B (d^n)) := by
  intro F
  have np : 1 < d^n := Nat.one_lt_pow hn.ne' hd
  have p := B_pos np
  have nn : (0:ℝ) < n := by positivity
  have lower : Delta x.a x.h*B (d^n) ≤ F := by
    simpa only [F,single_block,exact_size] using
      (F3_finite (b := 0) x.left x.right (le_of_lt np) (le_refl 1)
        hq (le_refl 0) zero_lt_one (by rw [exact_size]; omega) x.h noG).1
  have upper : F ≤ Delta x.a x.h*(B (d^n)+18*√(B (d^n))) := by
    simpa only [F,single_block,exact_size] using
      (le_min_iff.mp (F3_upper (b := 0) (q := q) x.left x.right (le_of_lt np)
        (le_refl 1) (le_refl 0) zero_lt_one x.h noG)).2
  have g : Delta x.a x.h ≤ 1+H :=
    add_le_add_right ((delta_linear x.left x.right _).trans x.height) _
  have e : Delta x.a x.h * B d = Delta x.a x.h * B (d^n) / n := by
    rw [B_pow]; field_simp
  have u : 18 * (1+H) * B d / √(B (d^n)) = (1+H)*(18*√(B (d^n)))/n := by
    field_simp
    rw [sq_sqrt p.le,B_pow]
    ring
  rw [e,u,← sub_div,abs_div,abs_of_pos nn,abs_of_nonneg (sub_nonneg.mpr lower)]
  apply div_le_div_of_nonneg_right _ nn.le
  linarith [mul_le_mul_of_nonneg_right g (show 0 ≤ 18*√(B (d^n)) by positivity)]

theorem uniform_one (hd : 2 ≤ d) (H : ℝ) (q : ℕ → ℕ) (hq : ∀ᶠ n in atTop, 1 ≤ q n)
    (noG : Bool) :
    let u := fun n (x : Strip H) => F3 x.a noG (d^n) 1 0 (q n) 0 x.h / n - Delta x.a x.h * B d
    UniformlyZero u ∧ Tendsto (supAbs u) atTop (𝓝 0) := by
  intro u
  suffices z : UniformlyZero u from ⟨z,z.sup_tendsto⟩
  have lim := (tendsto_const_nhds (x := 18*(1+H)*B d)).div_atTop
    (tendsto_sqrt_atTop.comp (bits_grow hd))
  intro η hη
  filter_upwards [eventually_gt_atTop 0,hq,lim.eventually (gt_mem_nhds hη)] with n hn h t
  exact fun x => lt_of_le_of_lt (uniform_one_estimate hd hn h noG x) t

theorem per_bit_from_uniform (ha : 0 < a) (hb : a < 1) (hd : 2 ≤ d) (hq : 1 ≤ q)
    (noG : Bool) :
    let f := fun n h => F3 a noG (d^n) 1 0 q 0 h / B (d^n)
    (∀ h, Tendsto (fun n => f n h) atTop (𝓝 (Delta a h))) ∧
    (∀ n : ℕ, 0 < n → Tendsto (f n) (𝓝[≠] 0) (𝓝 1)) ∧
    Tendsto (fun h => limUnder atTop (fun n => f n h)) (𝓝[≠] (0:ℝ)) (𝓝 1) ∧
    Tendsto (fun n => limUnder (𝓝[≠] (0:ℝ)) (f n)) atTop (𝓝 1) := by
  intro f
  have first (h : ℝ) : Tendsto (fun n => f n h) atTop (𝓝 (Delta a h)) := by
    have g := (uniform_one hd |h| (fun _ => q) (Eventually.of_forall fun _ => hq) noG).1
    have p : Tendsto (fun n : ℕ => F3 a noG (d^n) 1 0 q 0 h/n) atTop (𝓝 (Delta a h * B d)) := by
      rw [Metric.tendsto_nhds]
      intro η hη
      filter_upwards [g η hη] with n t
      rw [Real.dist_eq]
      exact t ⟨a,h,ha,hb,le_rfl⟩
    have l := p.div_const (B d)
    rw [mul_div_cancel_right₀ _ (B_pos hd).ne'] at l
    simpa only [f,B_pow,div_div]
      using l
  have second (n : ℕ) (hn : 0 < n) : Tendsto (f n) (𝓝[≠] 0) (𝓝 1) := by
    have μp : 0 < mu a := lt_min ha (sub_pos.mpr hb)
    have dn := Nat.one_lt_pow hn.ne' (show 1 < d from hd)
    have t := ((delta_at_zero ha hb).const_mul 2).const_add 1
    rw [mul_zero,add_zero] at t
    apply (t.mono_left nhdsWithin_le_nhds).congr'
    have r : 0 < mu a/(20*↑(d^n:ℕ)) := by positivity
    filter_upwards [((delta_at_zero ha hb).eventually (gt_mem_nhds r)).filter_mono
      nhdsWithin_le_nhds] with h small
    have e := F3_height ha hb (le_of_lt dn) (le_refl 1) hq (le_refl 0) zero_lt_one
      (.inl (rfl : (0:ℕ)=0)) h noG
    simp only [exact_size,single_block] at e
    unfold f
    rw [e (Or.inl (le_of_lt small)),mul_div_cancel_right₀ _ (B_pos dn).ne']
  refine ⟨first,second,?_,?_⟩
  · have lim := ((delta_at_zero ha hb).const_add 1).mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
    rw [add_zero] at lim
    exact lim.congr fun h => (first h).limUnder_eq.symm
  · exact tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun n hn =>
      (second n hn).limUnder_eq.symm)

theorem one_term_scale (ha : 0 < a) (hb : a < 1) (hd : 2 ≤ d) (hq : 1 ≤ q)
    (noG : Bool) {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0))
    (grow : Tendsto (fun n => delta a (h n)*√(B (d^n))) atTop atTop) :
    Tendsto (fun n => (F3 a noG (d^n) 1 0 q 0 (h n) - B (d^n)) /
      (delta a (h n)*B (d^n))) atTop (𝓝 1) := by
  have b := repeated_bounds ha hb hd hq noG
  apply (b.scale_varying hh grow).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [J,b.base hn,show F3 a noG (d^n) 1 0 q 0 (h n) = repeated a d q noG n (h n)
    from F3_eq ha hb (Nat.pow_pos (by omega)) (le_refl 1) (le_refl 0) zero_lt_one (h n)]
