import ATG.PlaneEstimates
import ATG.ProductNoG
import ATG.ProductLimits

/-! The manuscript's lower estimates with only the cited ordinary
laws, the plane case of A 5.8, and the relevant clause of 8.1 or 8.3.
No comparison or family parameter indexed by the position is required. -/
namespace ATG
open Real Filter Topology
noncomputable section

variable {a h ε H : ℝ} {d N m b q : ℕ}

theorem plane_lower (laws : PlanarLaws) (flat : Theorem58) (comp : Theorem81)
    (ha : 0 < a) (hb : a < 1) (hn : 1 ≤ N) (hm : 1 ≤ m) (hq : 1 ≤ q)
    (he : 0 ≤ ε) (hs : ε < 1) (noG : Bool) (ht : 0 < theta (alpha ε) (beta b q)) :
    Delta a h * (B N - B m) - loss a h N (alpha ε) (beta b q) ≤ F3 a noG N m b q ε h := by
  let P := trianglePlacement ha hb h
  simpa only [pow_one] using F3_product_lower ha hb hn 1 (laws.fullSpectrum P)
    hm hq he hs noG ht (fun A => specialize81 P laws flat comp A)

theorem plane_complex_lower (laws : PlanarLaws) (flat : Theorem58) (comp : Theorem81Complex)
    (ha : 0 < a) (hb : a < 1) (hn : 1 ≤ N) (hm : 1 ≤ m)
    (he : 0 ≤ ε) (hs : ε < 1) (ht : 0 < theta (alpha ε) 0) :
    Delta a h*(B N-B m) - loss a h N (alpha ε) 0 ≤ complexMin a h N m ε ∧
    ∀ b q, Delta a h*(B N-B m) - loss a h N (alpha ε) 0 ≤ F3 a true N m b q ε h := by
  let P := trianglePlacement ha hb h
  simpa only [pow_one] using product_min81 1 ha hb hn (laws.fullSpectrum P) hm he hs ht
    (specialize81_complex P laws flat comp _ _)

theorem plane_cosine_lower (laws : PlanarLaws) (flat : Theorem58) (comp : Theorem83)
    (ha : 0 < a) (hb : a < 1) (hn : 1 ≤ N) (hm : 1 ≤ m)
    (he : 0 ≤ ε) (hs : ε < 1) :
    Delta a h*bits ((1-ε^2)*N/m) ≤ complexMin a h N m ε ∧
    ∀ b q, Delta a h*bits ((1-ε^2)*N/m) ≤ F3 a true N m b q ε h := by
  let P := trianglePlacement ha hb h
  simpa only [pow_one] using product_min83 1 ha hb hn (laws.fullSpectrum P) hm he hs
    (specialize83 P laws flat comp _ _)

theorem plane_uniform_fixed (laws : PlanarLaws) (flat : Theorem58) (comp : Theorem81)
    (hd : 2 ≤ d) (H : ℝ) (p : ℕ → Budget) (noG : Bool)
    (he : Tendsto (fun n => (p n).ε) atTop (𝓝 0))
    (hy : Tendsto (fun n => (p n).ratio) atTop (𝓝 0))
    (hm : Tendsto (fun n => B (p n).m/n) atTop (𝓝 0)) :
    Tendsto (fun n => sSup (errors d H (fun n _ _ => p n) noG n)) atTop (𝓝 0) := by
  apply product_uniform_fixed hd H p noG he hy hm
  exact Eventually.of_forall fun _ _ => ⟨laws.fullSpectrum _,fun A => specialize81 _ laws flat comp A⟩

theorem plane_uniform (laws : PlanarLaws) (flat : Theorem58) (comp : Theorem81)
    (hd : 2 ≤ d) (noG : Bool) (m b q : ℕ → Strip H → ℕ) (ε : ℕ → Strip H → ℝ)
    (valid : ∀ᶠ n in atTop, ∀ x, 1 ≤ m n x ∧ 1 ≤ q n x ∧ 0 ≤ ε n x)
    (he : UniformlyZero ε)
    (hy : UniformlyZero (fun n x => (b n x:ℝ) / q n x))
    (hm : UniformlyZero (fun n x => B (m n x)/n)) :
    let err := fun n (x : Strip H) =>
      F3 x.a noG (d^n) (m n x) (b n x) (q n x) (ε n x) x.h/n - Delta x.a x.h*B d
    UniformlyZero err ∧
    (∀ᶠ n in atTop, BddAbove (Set.range (fun x => |err n x|))) ∧
    Tendsto (supAbs err) atTop (𝓝 0) := by
  apply product_uniform_arrays hd noG m b q ε valid he hy hm
  exact Eventually.of_forall fun _ _ => ⟨laws.fullSpectrum _,fun A => specialize81 _ laws flat comp A⟩

theorem plane_scale (laws : PlanarLaws) (flat : Theorem58) (comp : Theorem81)
    (ha : 0 < a) (hb : a < 1) (hd : 2 ≤ d)
    (h : ℕ → ℝ) (hg : Tendsto h atTop (𝓝 0)) (noG : Bool)
    (m b q : ℕ → ℕ) (ε : ℕ → ℝ)
    (valid : ∀ᶠ n in atTop, 1 ≤ m n ∧ 1 ≤ q n ∧ 0 ≤ ε n)
    (he : Tendsto ε atTop (𝓝 0))
    (hy : Tendsto (fun n => (b n:ℝ) / q n) atTop (𝓝 0))
    (hm : Tendsto (fun n => B (m n)/(delta a (h n)*B (d^n))) atTop (𝓝 0))
    (grow : Tendsto (fun n => delta a (h n)*√(B (d^n))) atTop atTop) :
    Tendsto (fun n => (F3 a noG (d^n) (m n) (b n) (q n) (ε n) (h n) - B (d^n)) /
      (delta a (h n)*B (d^n))) atTop (𝓝 1) := by
  apply product_scale_arrays ha hb hd h hg noG m b q ε valid he hy hm grow
  exact Eventually.of_forall fun _ => ⟨laws.fullSpectrum _,fun A => specialize81 _ laws flat comp A⟩

