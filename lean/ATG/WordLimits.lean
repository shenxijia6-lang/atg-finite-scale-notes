import ATG.WordExact
import ATG.EffectiveTensor

/-! §5 with word outputs. All equalities below use the very same
optimization problem for the moving and the collinear positions. -/
namespace ATG
open Real Filter Topology
noncomputable section

variable {a rate : ℝ} {d q : ℕ} {h r : ℕ → ℝ}

def wordSequence (ha : 0 < a) (hb : a < 1) (hd : 2 ≤ d) (q : ℕ)
    (noG : Bool) (n : ℕ) (h : ℝ) :=
  wordCost ha hb (show 1 ≤ d by omega) noG n 1 0 q 0 h

theorem wordSequence_eq (ha : 0 < a) (hb : a < 1) (hd : 2 ≤ d) (q : ℕ) (noG : Bool) :
    wordSequence ha hb hd q noG = tensorSequence a d q noG := by
  funext n h
  exact wordCost_eq ha hb _ noG n 1 0 q 0 h

theorem word_coefficients (ha : 0 < a) (hb : a < 1) (hd : 2 ≤ d) (hq : 1 ≤ q) (noG : Bool) :
    let f := fun n h => wordSequence ha hb hd q noG n h / B (d^n)
    let g := fun n h => (f n h - 1)/h^2
    (∀ h, Tendsto (fun n => f n h) atTop (𝓝 (Delta a h))) ∧
    (∀ h : ℝ, h ≠ 0 → Tendsto (fun n => g n h) atTop (𝓝 (delta a h/h^2))) ∧
    (∀ n : ℕ, 0 < n → Tendsto (f n) (𝓝[≠] 0) (𝓝 1) ∧
      Tendsto (g n) (𝓝[≠] 0) (𝓝 (1/(2*a*(1-a))))) ∧
    (Tendsto (fun h => limUnder atTop (fun n => f n h)) (𝓝[≠] (0:ℝ)) (𝓝 1) ∧
      Tendsto (fun n => limUnder (𝓝[≠] (0:ℝ)) (f n)) atTop (𝓝 1)) ∧
    (Tendsto (fun h => limUnder atTop (fun n => g n h)) (𝓝[≠] (0:ℝ)) (𝓝 (1/(4*a*(1-a)))) ∧
      Tendsto (fun n => limUnder (𝓝[≠] (0:ℝ)) (g n)) atTop (𝓝 (1/(2*a*(1-a))))) := by
  rw [wordSequence_eq]
  exact F3_coefficients ha hb hd hq noG

theorem word_exponential (ha : 0 < a) (hb : a < 1) (hd : 2 ≤ d) (hq : 1 ≤ q)
    (hp : 0 < rate) (hr : Tendsto r atTop (𝓝 0))
    (e : ∀ᶠ n in atTop, delta a (h n) = ((d:ℝ)^n)^(-rate+r n)) (noG : Bool) :
    let j := fun n => J a d (wordSequence ha hb hd q noG) n (h n)
    Tendsto h atTop (𝓝[≠] 0) ∧
    (1+min 1 rate ≤ liminf j atTop ∧ liminf j atTop ≤ limsup j atTop ∧
      limsup j atTop ≤ 2) ∧ ¬ Tendsto j atTop (𝓝 1) := by
  rw [wordSequence_eq]
  exact F3_exponential ha hb hd hq hp hr e noG

theorem word_sufficient {w : ℕ → ℝ} {X Y Z : ℕ → ℕ}
    (ha : 0 < a) (hb : a < 1) (hd : 2 ≤ d) (hq : 1 ≤ q)
    (hp : 0 < rate) (hl : rate < 1)
    (hr : Tendsto r atTop (𝓝 0)) (hw : Tendsto w atTop (𝓝 0))
    (e : ∀ᶠ n in atTop, delta a (h n) = ((d:ℝ)^n)^(-rate+r n))
    (dims : ∀ᶠ n in atTop, wordExact (show 1 ≤ d by omega) n (X n) (Y n) (Z n))
    (width : ∀ᶠ n in atTop, rho (d^n) (Z n) = ((d:ℝ)^n)^(-rate+w n))
    (extra : Tendsto (fun n => (gap (d^n) (X n) (Z n) + gap (d^n) (Y n) (Z n)) /
      (delta a (h n)*B (d^n))) atTop (𝓝 0)) :
    Tendsto (fun n => J a d (wordSequence ha hb hd q true) n (h n)) atTop (𝓝 (1+rate)) := by
  rw [wordSequence_eq]
  simp only [wordExact_iff] at dims
  exact F3_sufficient ha hb hd hq hp hl hr hw e dims width extra

theorem word_effective {m q : ℕ → ℕ} {ε : ℕ → ℝ}
    (ha : 0 < a) (hb : a < 1) (hd : 2 ≤ d) (noG : Bool)
    (hm : ∀ᶠ n in atTop, 1 ≤ m n) (hq : ∀ᶠ n in atTop, 1 ≤ q n)
    (he : ∀ᶠ n in atTop, 0 ≤ ε n) (ts : Tendsto ε atTop (𝓝 0))
    (tm : Tendsto (fun n : ℕ => B (m n)/(n:ℝ)) atTop (𝓝 0)) :
    let K := fun n => effective (d^n) (m n) (ε n)
    let F := fun n h => wordCost ha hb (show 1 ≤ d by omega) noG n (m n) 0 (q n) (ε n) h
    let f := fun n h => (F n h-F n 0)/(delta a h*B (K n))
    Tendsto (fun n => B (K n)/B (d^n)) atTop (𝓝 1) ∧
    Tendsto (fun n => B (K n)) atTop atTop ∧
    (∀ᶠ n in atTop, 1 < K n ∧ F n 0 = B (K n) ∧
      (∀ᶠ h in 𝓝[≠] (0:ℝ), f n h = 2) ∧ Tendsto (f n) (𝓝[≠] 0) (𝓝 2)) ∧
    (∀ h : ℝ, h ≠ 0 → Tendsto (fun n => f n h) atTop (𝓝 1)) ∧
    Tendsto (fun h => limUnder atTop (fun n => f n h)) (𝓝[≠] (0:ℝ)) (𝓝 1) ∧
    Tendsto (fun n => limUnder (𝓝[≠] (0:ℝ)) (f n)) atTop (𝓝 2) := by
  simp only [wordCost_eq]
  exact F3_effective_limits ha hb hd noG hm hq he ts tm

/-- The desired upper bound for a given sequence, in the single-term exact
model. Its unrestricted validity for 0 < rate < 1 is left open in §5. -/
def matchingUpper (ha : 0 < a) (hb : a < 1) (hd : 2 ≤ d) (q : ℕ)
    (h : ℕ → ℝ) (rate : ℝ) : Prop :=
  limsup (fun n => J a d (wordSequence ha hb hd q true) n (h n)) atTop ≤ 1+rate
