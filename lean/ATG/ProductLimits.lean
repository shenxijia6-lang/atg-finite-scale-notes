import ATG.BudgetTails
import ATG.ProductLower

/-! (1) and (2) from the common geometric majorant of 8.1. At each
position and scale, only the actual denominator and modulus occur. -/
namespace ATG
open Real Filter Topology
noncomputable section

variable {d : ℕ} {H a : ℝ}

theorem Budget.lower_product (p : Budget) (ha : 0 < a) (hb : a < 1) {h : ℝ}
    (hd : 1 ≤ d) (n : ℕ) (noG : Bool) (F : SiteSpectrum (trianglePlacement ha hb h))
    (external : ∀ A : ProductError (triangleLabel hd) n p.b p.q, Comparison81Product F A) :
    p.lowerAt a h (d^n) noG :=
  fun t => F3_product_lower ha hb hd n F p.hm p.hq p.he p.hs noG t external

theorem product_uniform_arrays (hd : 2 ≤ d) (noG : Bool)
    (m b q : ℕ → Strip H → ℕ) (ε : ℕ → Strip H → ℝ)
    (valid : ∀ᶠ n in atTop, ∀ x, 1 ≤ m n x ∧ 1 ≤ q n x ∧ 0 ≤ ε n x)
    (he : UniformlyZero ε)
    (hy : UniformlyZero (fun n x => (b n x:ℝ) / q n x))
    (hm : UniformlyZero (fun n x => B (m n x)/n))
    (external : ∀ᶠ n in atTop, ∀ x : Strip H,
      ∃ F : SiteSpectrum (trianglePlacement x.left x.right x.h),
        ∀ A : ProductError (triangleLabel (show 1 ≤ d by omega)) n (b n x) (q n x),
          Comparison81Product F A) :
    let err := fun n (x : Strip H) =>
      F3 x.a noG (d^n) (m n x) (b n x) (q n x) (ε n x) x.h/n - Delta x.a x.h*B d
    UniformlyZero err ∧
    (∀ᶠ n in atTop, BddAbove (Set.range (fun x => |err n x|))) ∧
    Tendsto (supAbs err) atTop (𝓝 0) := by
  apply uniform_arrays_of_lower hd noG m b q ε valid he hy hm
  filter_upwards [external] with n en
  intro x p eb eq
  obtain ⟨F,ext⟩ := en x
  apply p.lower_product x.left x.right (by omega) n noG F
  rwa [eb,eq]

theorem product_scale_arrays (ha : 0 < a) (hb : a < 1) (hd : 2 ≤ d)
    (h : ℕ → ℝ) (hg : Tendsto h atTop (𝓝 0)) (noG : Bool)
    (m b q : ℕ → ℕ) (ε : ℕ → ℝ)
    (valid : ∀ᶠ n in atTop, 1 ≤ m n ∧ 1 ≤ q n ∧ 0 ≤ ε n)
    (he : Tendsto ε atTop (𝓝 0))
    (hy : Tendsto (fun n => (b n:ℝ) / q n) atTop (𝓝 0))
    (hm : Tendsto (fun n => B (m n)/(delta a (h n)*B (d^n))) atTop (𝓝 0))
    (grow : Tendsto (fun n => delta a (h n)*√(B (d^n))) atTop atTop)
    (external : ∀ᶠ n in atTop, ∃ F : SiteSpectrum (trianglePlacement ha hb (h n)),
      ∀ A : ProductError (triangleLabel (show 1 ≤ d by omega)) n (b n) (q n),
        Comparison81Product F A) :
    Tendsto (fun n => (F3 a noG (d^n) (m n) (b n) (q n) (ε n) (h n) - B (d^n)) /
      (delta a (h n)*B (d^n))) atTop (𝓝 1) := by
  apply scale_arrays_of_lower ha hb hd h hg noG m b q ε valid he hy hm grow
  filter_upwards [external] with n en
  intro p eb eq
  obtain ⟨F,ext⟩ := en
  apply p.lower_product ha hb (by omega) n noG F
  rwa [eb,eq]

theorem product_uniform_fixed (hd : 2 ≤ d) (H : ℝ) (p : ℕ → Budget) (noG : Bool)
    (he : Tendsto (fun n => (p n).ε) atTop (𝓝 0))
    (hy : Tendsto (fun n => (p n).ratio) atTop (𝓝 0))
    (hm : Tendsto (fun n => B (p n).m/n) atTop (𝓝 0))
    (external : ∀ᶠ n in atTop, ∀ x : Strip H,
      ∃ F : SiteSpectrum (trianglePlacement x.left x.right x.h),
        ∀ A : ProductError (triangleLabel (show 1 ≤ d by omega)) n (p n).b (p n).q,
          Comparison81Product F A) :
    Tendsto (fun n => sSup (errors d H (fun n _ _ => p n) noG n)) atTop (𝓝 0) := by
  have e : ∀ᶠ n in atTop, ∀ x : Strip H, (p n).lowerAt x.a x.h (d^n) noG := by
    filter_upwards [external] with n en
    intro x
    obtain ⟨F,ext⟩ := en x
    exact (p n).lower_product x.left x.right (by omega) n noG F ext
  have t := (uniform_positions_of_lower (H := H) hd (fun n _ => p n) noG (uniform_const he)
    (uniform_const hy) (uniform_const hm) e).2.2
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
