import ATG.Extraction

namespace ATG
open Filter Topology Real
noncomputable section
variable {a ε : ℝ} {N m b q d : ℕ}

theorem triangle_upper (ha : 0 < a) (hb : a < 1) (hn : 0 < N)
    (hm : 0 < m) (he : 0 ≤ ε) (hs : ε < 1) (h : ℝ) (noG : Bool) :
    let t := B (block (retain N 0 ε) m)
    triMin a noG N m b q ε h ≤ min ((1+2*delta a h)*t) ((1+delta a h)*(t+18*√t)) := by
  let K := block (retain N 0 ε) m
  have opt := tri_attained (noG := noG) (b := b) (q := q) ha hb hn hm he hs h
  refine le_min (opt.2 (tree_price hn hm he hs)) ?_
  obtain ⟨s,hp,price,t,et⟩ := extraction (block_cover (omitted he hs hn).1 hm).1
  apply (opt.2 (block_price hn hm he hs et hp hp hp)).trans
  have eq : cost3 a h s s s = (1+delta a h)*(2*B s) := by
    unfold cost3 delta
    ring
  rw [eq]
  exact mul_le_mul_of_nonneg_left price (by linarith [(coefficients ha hb h).1])

def repeated (a : ℝ) (d q : ℕ) (noG : Bool) (n : ℕ) :=
  triMin a noG (d^n) 1 0 q 0

@[simp] theorem exact_size (N b : ℕ) : retain N b 0 = N := by simp [retain]
@[simp] theorem single_block (R : ℕ) : block R 1 = R := by simp [block]

theorem repeated_bounds (ha : 0 < a) (hb : a < 1) (hd : 2 ≤ d) (hq : 1 ≤ q) (noG : Bool) :
    Bounds a d (repeated a d q noG) := by
  have pd : 0 < d := by omega
  refine ⟨ha,hb,hd,?_,?_⟩
  · intro n _ h
    have hn := Nat.pow_pos (n := n) pd
    have opt := tri_attained (b := 0) (q := q) (noG := noG) ha hb hn Nat.one_pos
      (le_refl 0) zero_lt_one h
    obtain ⟨t⟩ := tri_terms hq opt.1
    have lo := t.pick (by rw [exact_size]; exact hn) le_rfl
    have hi := opt.2 (tree_price hn Nat.one_pos (le_refl 0) zero_lt_one)
    simp only [exact_size,single_block] at lo hi
    exact ⟨lo,hi⟩
  · intro n _ h
    simpa only [exact_size, single_block, repeated] using
      (triangle_upper (b := 0) (q := q) ha hb (Nat.pow_pos (n := n) pd) Nat.one_pos
        (le_refl 0) zero_lt_one h noG).trans (min_le_right ..)

theorem triangle_limits (ha : 0 < a) (hb : a < 1) (hd : 2 ≤ d) (hq : 1 ≤ q) (noG : Bool) :
    let F := repeated a d q noG
    Tendsto (fun h => limUnder atTop (fun n => J a d F n h)) (𝓝[≠] (0:ℝ)) (𝓝 1) ∧
    Tendsto (fun n => limUnder (𝓝[≠] (0:ℝ)) (J a d F n)) atTop (𝓝 2) :=
  (repeated_bounds ha hb hd hq noG).iterated

theorem triangle_inner (ha : 0 < a) (hb : a < 1) (hd : 2 ≤ d) (hq : 1 ≤ q) (noG : Bool) :
    let F := repeated a d q noG
    (∀ h : ℝ, h ≠ 0 → Tendsto (fun n => J a d F n h) atTop (𝓝 1)) ∧
    (∀ n : ℕ, 0 < n → F n 0 = B (d^n) ∧ ∀ᶠ h in 𝓝[≠] 0, J a d F n h = 2) := by
  have w := repeated_bounds ha hb hd hq noG
  exact ⟨fun _ e => w.scale e, fun _ hn => ⟨w.base hn,w.flat hn⟩⟩
