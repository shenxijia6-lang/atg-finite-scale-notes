import ATG.Uniform

/-! T13. The only parameters of a varying budget are admissible positions.
The three uniform little-o conditions supply their own eventual bounds. -/
namespace ATG
open Real Filter Topology
noncomputable section

def UniformlyZero {X : Type} (g : ℕ → X → ℝ) :=
  ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ x, |g n x| < η

def supAbs {X : Type} (g : ℕ → X → ℝ) (n : ℕ) :=
  sSup (Set.range (fun x => |g n x|))

variable {X : Type} {g : ℕ → X → ℝ}

theorem UniformlyZero.sup_tendsto (hg : UniformlyZero g) :
    Tendsto (supAbs g) atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro r hr
    exact Eventually.of_forall fun n => hr.trans_le
      (Real.sSup_nonneg fun y ⟨_,hy⟩ => hy ▸ abs_nonneg _)
  · intro r hr
    filter_upwards [hg (r/2) (half_pos hr)] with n hn
    cases isEmpty_or_nonempty X with
    | inl e =>
      rw [supAbs,Set.range_eq_empty,Real.sSup_empty]
      exact hr
    | inr e =>
      exact lt_of_le_of_lt (csSup_le (Set.range_nonempty _) fun _ ⟨x,hx⟩ =>
        hx ▸ (hn x).le) (half_lt_self hr)

theorem UniformlyZero.control (hg : UniformlyZero g) :
    ∀ᶠ n in atTop, ∀ x, g n x ≤ supAbs g n := by
  filter_upwards [hg 1 zero_lt_one] with n hn
  intro x
  have b : BddAbove (Set.range (fun x => |g n x|)) := by
    refine ⟨1,?_⟩
    rintro _ ⟨y,rfl⟩
    exact (hn y).le
  exact (le_abs_self _).trans (le_csSup b (Set.mem_range_self x))

theorem uniform_const {u : ℕ → ℝ} (h : Tendsto u atTop (𝓝 0)) :
    UniformlyZero (fun n (_ : X) => u n) := by
  intro η hη
  filter_upwards [Metric.tendsto_nhds.mp h η hη] with n hn
  intro _
  simpa [Real.dist_eq] using hn

structure Strip (H : ℝ) where
  a : ℝ
  h : ℝ
  left : 0 < a
  right : a < 1
  height : |h| ≤ H

variable {d N : ℕ} {H : ℝ}

def positionError (d : ℕ) (p : ℕ → Strip H → Budget) (noG : Bool) (n : ℕ) (x : Strip H) :=
  (p n x).cost x.a x.h (d^n) noG / n - Delta x.a x.h * B d

theorem Budget.nonneg (p : Budget) {a : ℝ} (ha : 0 < a) (hb : a < 1)
    (hn : 1 ≤ N) (noG : Bool) (h : ℝ) : 0 ≤ p.cost a h N noG := by
  obtain ⟨_,_,t,_,hm⟩ := (F3_min (b := p.b) (q := p.q) (noG := noG)
    ha hb hn p.hm p.he p.hs h).1
  obtain ⟨i,e⟩ := hm.1
  exact (cost_nonneg a h (t i).pos.1 (t i).pos.2.1 (t i).pos.2.2).trans_eq e

theorem position_bounded (hd : 2 ≤ d) (p : ℕ → Strip H → Budget) (noG : Bool) (n : ℕ) :
    BddAbove (Set.range (fun x => |positionError d p noG n x|)) := by
  have dp : 0 < d := by omega
  have np : 0 < d^n := Nat.pow_pos dp
  refine ⟨(1+H)*(B (d^n)+18*√(B (d^n)))/n + (1+H)*B d,?_⟩
  rintro _ ⟨x,rfl⟩
  let t := p n x
  have h : Delta x.a x.h ≤ 1+H := add_le_add_right
    ((delta_linear x.left x.right _).trans x.height) _
  have lo := t.nonneg x.left x.right np noG x.h
  have bn := B_nn np
  have up : t.cost x.a x.h (d^n) noG ≤ (1+H)*(B (d^n)+18*√(B (d^n))) :=
    (upper_bound x.left x.right np t.hm t.he t.hs noG).trans
      (mul_le_mul_of_nonneg_right h (by positivity))
  unfold positionError
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (div_nonneg lo (Nat.cast_nonneg _)),
    abs_of_nonneg (mul_nonneg (delta_positive _ _).le (B_nn dp))]
  exact add_le_add (div_le_div_of_nonneg_right up (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right h (B_nn dp))

theorem uniform_positions_of_lower (hd : 2 ≤ d) (p : ℕ → Strip H → Budget) (noG : Bool)
    (he : UniformlyZero (fun n x => (p n x).ε))
    (hy : UniformlyZero (fun n x => (p n x).ratio))
    (hm : UniformlyZero (fun n x => B (p n x).m/n))
    (external : ∀ᶠ n in atTop, ∀ x : Strip H,
      (p n x).lowerAt x.a x.h (d^n) noG) :
    UniformlyZero (positionError d p noG) ∧
    (∀ n, BddAbove (Set.range (fun x => |positionError d p noG n x|))) ∧
    Tendsto (supAbs (positionError d p noG)) atTop (𝓝 0) := by
  let E := supAbs (fun n x => (p n x).ε)
  let Y := supAbs (fun n x => (p n x).ratio)
  let M := fun n : ℕ => supAbs (fun n x => B (p n x).m/n) n * n
  have dp : 0 < d := by omega
  have lm : Tendsto (fun n : ℕ => M n / n) atTop (𝓝 0) := by
    apply hm.sup_tendsto.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (mul_div_cancel_right₀ _ (by positivity : (n:ℝ) ≠ 0)).symm
  have lim := envelope_limit hd H he.sup_tendsto hy.sup_tendsto lm
  have pos := (theta_limit he.sup_tendsto hy.sup_tendsto).eventually (lt_mem_nhds zero_lt_one)
  suffices t : UniformlyZero (positionError d p noG) from
    ⟨t,position_bounded hd p noG,t.sup_tendsto⟩
  intro η hη
  filter_upwards [eventually_gt_atTop 0,he.control,hy.control,hm.control,external,pos,
    lim.eventually (gt_mem_nhds hη)] with n hn e y m ext gt small
  intro x
  have nz : (0:ℝ) < n := by positivity
  have b : B (p n x).m ≤ M n := (div_le_iff₀ nz).mp (m x)
  have l := (p n x).uniform_of_lower (Nat.pow_pos dp) x.left x.right x.height
    (e x) (y x) b gt noG (ext x)
  have w : Delta x.a x.h * B d = Delta x.a x.h * B (d^n)/n := by rw [B_pow]; field_simp
  rw [positionError,w,← sub_div,abs_div,abs_of_pos nz]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right l nz.le) small

theorem uniform_positions (hd : 2 ≤ d) (p : ℕ → Strip H → Budget) (noG : Bool)
    (he : UniformlyZero (fun n x => (p n x).ε))
    (hy : UniformlyZero (fun n x => (p n x).ratio))
    (hm : UniformlyZero (fun n x => B (p n x).m/n))
    (external : ∀ᶠ n in atTop, ∀ x : Strip H,
      ∃ P : PlaneSpectrum x.a x.h, Comparison81 P (d^n)) :
    UniformlyZero (positionError d p noG) ∧
    (∀ n, BddAbove (Set.range (fun x => |positionError d p noG n x|))) ∧
    Tendsto (supAbs (positionError d p noG)) atTop (𝓝 0) := by
  apply uniform_positions_of_lower hd p noG he hy hm
  filter_upwards [external] with n en
  intro x
  obtain ⟨P,input⟩ := en x
  exact (p n x).lower_three (Nat.one_le_pow _ _ (by omega)) x.left x.right P input noG

theorem uniform_fixed (hd : 2 ≤ d) (H : ℝ) (p : ℕ → Budget) (noG : Bool)
    (he : Tendsto (fun n => (p n).ε) atTop (𝓝 0))
    (hy : Tendsto (fun n => (p n).ratio) atTop (𝓝 0))
    (hm : Tendsto (fun n => B (p n).m/n) atTop (𝓝 0))
    (external : ∀ᶠ n in atTop, ∀ x : Strip H,
      ∃ P : PlaneSpectrum x.a x.h, Comparison81 P (d^n)) :
    Tendsto (fun n => sSup (errors d H (fun n _ _ => p n) noG n)) atTop (𝓝 0) := by
  have t := (uniform_positions (H := H) hd (fun n _ => p n) noG (uniform_const he)
    (uniform_const hy) (uniform_const hm) external).2.2
  apply t.congr
  intro n
  unfold supAbs
  congr 1
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.a,x.h,x.left,x.right,x.height,rfl⟩
  · rintro ⟨a,h,ha,hb,hh,rfl⟩
    exact ⟨⟨a,h,ha,hb,hh⟩,rfl⟩
