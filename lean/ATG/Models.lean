import ATG.Budget
import ATG.Remainder

namespace ATG
open Filter Topology Real
noncomputable section

-- External feasible prices indexed by N, m, b, q, ε and h for fixed a.
abbrev Prices := ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → Set ℝ

structure Reduction (P : Prices) (a : ℝ) (N m b q : ℕ) (ε h : ℝ) : Prop where
  terms : ∀ C ∈ P N m b q ε h, Nonempty (Terms (retain N b ε) m a h C)
  tree : (1+2*delta a h)*B (block (retain N 0 ε) m) ∈ P N m b q ε h

theorem finitePrices (P : Prices) {a : ℝ} (ha : 0 < a) (hb : a < 1)
    (reduce : ∀ N m b q : ℕ, ∀ ε h : ℝ, 1 ≤ N → 1 ≤ m → 1 ≤ q → 0 ≤ ε → ε < 1 →
      1 ≤ retain N b ε → Reduction P a N m b q ε h)
    {N m b q : ℕ} {ε h F : ℝ} (hn : 1 ≤ N) (hm : 1 ≤ m) (hq : 1 ≤ q)
    (he : 0 ≤ ε) (he' : ε < 1) (hr : 1 ≤ retain N b ε)
    (opt : IsLeast (P N m b q ε h) F) :
    let K := block (retain N b ε) m
    (1+delta a h)*B K ≤ F ∧
    (0 < delta a h → delta a h ≤ mu a/20 →
      (1+delta a h)*B K + delta a h*min (B K) (bits (mu a/(20*delta a h))) ≤ F) ∧
    (K = block (retain N 0 ε) m → delta a h ≤ mu a/(20*K) →
      F = (1+2*delta a h)*B K) := by
  have w := reduce N m b q ε h hn hm hq he he' hr
  obtain ⟨t⟩ := w.terms F opt.1
  exact finiteBounds ha hb hm hr t (opt.2 w.tree)

-- Only at m=1, b=ε=0. These hypotheses do not use the general ATG comparison theorem.
theorem counterexample (P : Prices) {a : ℝ} (ha : 0 < a) (hb : a < 1)
    {d : ℕ} (hd : 2 ≤ d)
    (reduce : ∀ q : ℕ, 1 ≤ q → ∀ n : ℕ, 1 ≤ n → ∀ h : ℝ,
      Reduction P a (d^n) 1 0 q 0 h)
    (extract : ∀ q : ℕ, 1 ≤ q → ∀ n : ℕ, 1 ≤ n → ∀ h : ℝ,
      ∃ C ∈ P (d^n) 1 0 q 0 h, C ≤ (1+delta a h)*(B (d^n)+18*√(B (d^n))))
    (q : ℕ) (hq : 1 ≤ q) (F : ℕ → ℝ → ℝ)
    (opt : ∀ n : ℕ, 1 ≤ n → ∀ h : ℝ, IsLeast (P (d^n) 1 0 q 0 h) (F n h)) :
    Tendsto (fun h => limUnder atTop (fun n => J a d F n h)) (𝓝[≠] (0:ℝ)) (𝓝 1) ∧
    Tendsto (fun n => limUnder (𝓝[≠] (0:ℝ)) (J a d F n)) atTop (𝓝 2) := by
  apply Bounds.iterated
  refine ⟨ha,hb,hd,?_,?_⟩
  · intro n hn h
    have w := reduce q hq n hn h
    have o := opt n hn h
    obtain ⟨t⟩ := w.terms _ o.1
    have r : retain (d^n) 0 0 = d^n := by simp [retain, -Nat.cast_pow]
    have hr : 1 ≤ retain (d^n) 0 0 := by rw [r]; exact Nat.one_le_pow _ _ (by omega)
    have l := t.pick hr le_rfl
    have u := o.2 w.tree
    simp only [r, block, Nat.cast_one, div_one, Nat.ceil_natCast] at l u
    exact ⟨l,u⟩
  · intro n hn h
    obtain ⟨C,hC,e⟩ := extract q hq n hn h
    exact ((opt n hn h).2 hC).trans e

-- For fixed distances, four-point prices use N, q and ε. One term, b=0.
theorem fourPrices (P : ℕ → ℕ → ℝ → Set ℝ)
    {d e f i j k s M : ℝ} (ds : s ≤ d) (es : s ≤ e) (fs : s ≤ f)
    (hi : d+e-i ≤ M) (hj : e+f-j ≤ M) (hk : d+e+f-k ≤ M) (hm : 0 ≤ M)
    (reduce : ∀ N q : ℕ, ∀ ε : ℝ, 1 ≤ N → 1 ≤ q → 0 ≤ ε → ε < 1 →
      ∀ C ∈ P N q ε, ∃ a b c p t r, Four (retain N 0 ε) a b c p t r ∧
        cost4 d e f i j k a b c p t r ≤ C)
    (tree : ∀ N q : ℕ, ∀ ε : ℝ, 1 ≤ N → 1 ≤ q → 0 ≤ ε → ε < 1 →
      (d+e+f)*B (retain N 0 ε) ∈ P N q ε)
    {N q : ℕ} {ε : ℝ} (hn : 1 ≤ N) (hq : 1 ≤ q) (he : 0 ≤ ε) (he' : ε < 1)
    (small : 12*(retain N 0 ε : ℝ)*M < s) :
    IsLeast (P N q ε) ((d+e+f)*B (retain N 0 ε)) := by
  refine ⟨tree N q ε hn hq he he', ?_⟩
  intro C hC
  obtain ⟨a,b,c,p,t,r,w,l⟩ := reduce N q ε hn hq he he' C hC
  exact (fourExclusion w ds es fs hi hj hk hm small).1.trans l
