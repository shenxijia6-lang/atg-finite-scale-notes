import ATG.FreeWords
import ATG.SignedBounds

/-! Bounds stated directly for a shared word and a finite list of
wires per summand. Positions and budgets are kept under the suprema. -/
namespace ATG
open Real Filter Topology
noncomputable section

theorem plane_at_most (laws : PlanarLaws) {S : Type} [Fintype S] [Nonempty S]
    (P : S ↪ Plane) {I : S → Type} [∀ s, Fintype (I s)] {k m : ℕ}
    (t : Fin k → WireTerm I) (_hm : 1 ≤ m) (hkm : k ≤ m) {C : ℝ} (price : ∀ i, (t i).cost P ≤ C) :
    allPlaneValue P (∑ i, (t i).output) ≤ ((C + placedSemi P * B m : ℝ) : EReal) := by
  by_cases h : 1 ≤ k
  · exact plane_terms P laws t h hkm price
  · have e : k = 0 := by omega
    subst k
    simp [← laws.full_supremum,extendedPrice]

variable {d m b q : ℕ} {a h ε H : ℝ}

def wordCost (ha : 0 < a) (hb : a < 1) (hd : 1 ≤ d) (noG : Bool)
    (n m b q : ℕ) (ε h : ℝ) : ℝ :=
  sInf (powerMaximum hd n (trianglePlacement ha hb h) noG m b q ε)

/-- This equality has no regularity or eventual budget requirements. -/
theorem wordCost_eq (ha : 0 < a) (hb : a < 1) (hd : 1 ≤ d) (noG : Bool)
    (n m b q : ℕ) (ε h : ℝ) :
    wordCost ha hb hd noG n m b q ε h = F3 a noG (d^n) m b q ε h := by
  rw [wordCost,power_three,F3]

theorem word_minimum (ha : 0 < a) (hb : a < 1) (hd : 1 ≤ d) (n : ℕ)
    (hm : 1 ≤ m) (he : 0 ≤ ε) (hs : ε < 1) (noG : Bool) :
    IsLeast (powerMaximum hd n (trianglePlacement ha hb h) noG m b q ε)
      (wordCost ha hb hd noG n m b q ε h) := by
  rw [power_three,wordCost_eq]
  exact F3_min ha hb (Nat.one_le_pow _ _ hd) hm he hs h

theorem word_lower (laws : PlanarLaws) (flat : Theorem58) (comp : Theorem81)
    (ha : 0 < a) (hb : a < 1) (hd : 1 ≤ d) (n : ℕ)
    (hm : 1 ≤ m) (hq : 1 ≤ q) (he : 0 ≤ ε) (hs : ε < 1) (noG : Bool)
    (ht : 0 < 1 - alpha ε - beta b q) :
    let T := B (d^n)
    let x := alpha ε
    let y := beta b q
    Delta a h * (T-B m) - ((x+y)*(delta a h*T) + Delta a h*entropy x y)/(1-x-y) ≤
      wordCost ha hb hd noG n m b q ε h := by
  rw [wordCost_eq]
  exact plane_lower laws flat comp ha hb (Nat.one_le_pow _ _ hd) hm hq he hs noG ht

theorem word_uniform (laws : PlanarLaws) (flat : Theorem58) (comp : Theorem81)
    (hd : 2 ≤ d) (noG : Bool) (m b q : ℕ → Strip H → ℕ) (ε : ℕ → Strip H → ℝ)
    (valid : ∀ᶠ n in atTop, ∀ x, 1 ≤ m n x ∧ 1 ≤ q n x ∧ 0 ≤ ε n x)
    (he : UniformlyZero ε)
    (hy : UniformlyZero (fun n x => (b n x:ℝ) / q n x))
    (hm : UniformlyZero (fun n x => B (m n x)/n)) :
    let err := fun n (x : Strip H) =>
      wordCost x.left x.right (show 1 ≤ d by omega) noG n (m n x) (b n x) (q n x)
        (ε n x) x.h/n - Delta x.a x.h*B d
    UniformlyZero err ∧
    (∀ᶠ n in atTop, BddAbove (Set.range (fun x => |err n x|))) ∧
    Tendsto (fun n => sSup (Set.range (fun x => |err n x|))) atTop (𝓝 0) := by
  simp only [wordCost_eq]
  exact plane_uniform laws flat comp hd noG m b q ε valid he hy hm

theorem word_uniform_fixed (laws : PlanarLaws) (flat : Theorem58) (comp : Theorem81)
    (hd : 2 ≤ d) (H : ℝ) (p : ℕ → Budget) (noG : Bool)
    (he : Tendsto (fun n => (p n).ε) atTop (𝓝 0))
    (hy : Tendsto (fun n => ((p n).b:ℝ)/(p n).q) atTop (𝓝 0))
    (hm : Tendsto (fun n => B (p n).m/n) atTop (𝓝 0)) :
    Tendsto (fun n => sSup {y : ℝ | ∃ a h : ℝ, ∃ ha : 0 < a, ∃ hb : a < 1, |h| ≤ H ∧
      y = |wordCost ha hb (show 1 ≤ d by omega) noG n (p n).m (p n).b
        (p n).q (p n).ε h/n - Delta a h * B d|}) atTop (𝓝 0) := by
  simp only [wordCost_eq,exists_prop]
  exact plane_uniform_fixed laws flat comp hd H p noG he hy hm

theorem word_scale (laws : PlanarLaws) (flat : Theorem58) (comp : Theorem81)
    (ha : 0 < a) (hb : a < 1) (hd : 2 ≤ d)
    (h : ℕ → ℝ) (hg : Tendsto h atTop (𝓝 0)) (noG : Bool)
    (m b q : ℕ → ℕ) (ε : ℕ → ℝ)
    (valid : ∀ᶠ n in atTop, 1 ≤ m n ∧ 1 ≤ q n ∧ 0 ≤ ε n)
    (he : Tendsto ε atTop (𝓝 0))
    (hy : Tendsto (fun n => (b n:ℝ) / q n) atTop (𝓝 0))
    (hm : Tendsto (fun n => B (m n)/(delta a (h n)*B (d^n))) atTop (𝓝 0))
    (grow : Tendsto (fun n => delta a (h n)*√(B (d^n))) atTop atTop) :
    Tendsto (fun n => (wordCost ha hb (show 1 ≤ d by omega) noG n
        (m n) (b n) (q n) (ε n) (h n) - B (d^n))/(delta a (h n)*B (d^n)))
      atTop (𝓝 1) := by
  simp only [wordCost_eq]
  exact plane_scale laws flat comp ha hb hd h hg noG m b q ε valid he hy hm grow

