import ATG.Minimax
import ATG.FourConsequences

/-! Main finite and iterated results stated on actual tensor-product
restrictions. No comparison theorem or spectral family is imported here. -/
namespace ATG
open Filter Topology Real
noncomputable section
variable {N m b q d : ℕ} {ε a v : ℝ}

theorem F3_upper (ha : 0 < a) (hb : a < 1)
    (hn : 1 ≤ N) (hm : 1 ≤ m) (he : 0 ≤ ε) (hs : ε < 1) (h : ℝ) (noG : Bool) :
    let t := B (block (retain N 0 ε) m)
    F3 a noG N m b q ε h ≤ min ((1+2*delta a h)*t) (Delta a h*(t+18*√t)) := by
  rw [F3_eq ha hb hn hm he hs]
  exact triangle_upper ha hb hn hm he hs h noG

theorem F3_finite (ha : 0 < a) (hb : a < 1)
    (hn : 1 ≤ N) (hm : 1 ≤ m) (hq : 1 ≤ q) (he : 0 ≤ ε) (hs : ε < 1)
    (hr : 1 ≤ retain N b ε) (h : ℝ) (noG : Bool) :
    let K := block (retain N b ε) m
    let F := F3 a noG N m b q ε h
    Delta a h * B K ≤ F ∧
    (0 < delta a h → delta a h ≤ mu a/20 →
      Delta a h * B K + delta a h*min (B K) (bits (mu a/(20*delta a h))) ≤ F) ∧
    (K = block (retain N 0 ε) m → delta a h ≤ mu a/(20*K) →
      F = (1+2*delta a h)*B K) := by
  rw [F3_eq ha hb hn hm he hs]
  exact triangle_finite ha hb hn hm hq he hs hr h noG

theorem F3_repeated (ha : 0 < a) (hb : a < 1) (hd : 2 ≤ d) (q : ℕ) (noG : Bool) :
    (fun n => F3 a noG (d^n) 1 0 q 0) = repeated a d q noG := by
  funext n h
  exact F3_eq ha hb (Nat.pow_pos (by omega)) Nat.one_pos (le_refl 0) zero_lt_one h

theorem F3_limits (ha : 0 < a) (hb : a < 1) (hd : 2 ≤ d) (hq : 1 ≤ q) (noG : Bool) :
    let F := fun n => F3 a noG (d^n) 1 0 q 0
    (∀ h : ℝ, h ≠ 0 → Tendsto (fun n => J a d F n h) atTop (𝓝 1)) ∧
    (∀ n : ℕ, 0 < n → F n 0 = B (d^n) ∧ ∀ᶠ h in 𝓝[≠] 0, J a d F n h = 2) ∧
    Tendsto (fun h => limUnder atTop (fun n => J a d F n h)) (𝓝[≠] (0:ℝ)) (𝓝 1) ∧
    Tendsto (fun n => limUnder (𝓝[≠] (0:ℝ)) (J a d F n)) atTop (𝓝 2) := by
  rw [F3_repeated ha hb hd]
  obtain ⟨u,w⟩ := triangle_inner ha hb hd hq noG
  exact ⟨u,w,triangle_limits ha hb hd hq noG⟩

def F4 (p : Layout) (noG : Bool) (N q : ℕ) (ε : ℝ) := sInf (layoutPrices p noG N q ε)

theorem exact_four (Z : Out4 N) :
    Admissible (coeff4 N) (shared4 N) Z 0 q 0 true ↔ Z = shared4 N :=
  no_errors (coeff4_inj N) (shared4_coeff N)

theorem F4_moving (N q : ℕ) (he : 0 ≤ ε) (noG : Bool) (v : ℝ) :
    (fun u => F4 (moving v u) noG N q ε) = movingMin N q ε noG v := by
  funext u
  rw [F4,moving_prices _ _ _ _ he,movingMin]

theorem F4_path (hn : 1 ≤ N) (hq : 1 ≤ q) (he : 0 ≤ ε) (hs : ε < 1)
    (hv : 0 < v) (vs : v ≤ 1/(6*√(retain N 0 ε))) (noG : Bool)
    {u : ℝ} (hu : |u| ≤ v/2) :
    F4 (moving v u) noG N q ε = path v u * B (retain N 0 ε) := by
  have small := (moving_region (omitted he hs hn).1 hv vs hu).2.2
  have p := (Q hn hq he hs noG (moving v u) small).csInf_eq
  have e : routeLength (moving v u) = path v u := by
    norm_num [routeLength,path,moving,d12,d23,d34,length,
      show side 1 (-v) = side 1 v by simp [side]]
  exact p.trans (congrArg (· * B (retain N 0 ε)) e)

theorem F4_crossing (hn : 1 ≤ N) (hq : 1 ≤ q) (he : 0 ≤ ε) (hs : ε < 1)
    (hr : 2 ≤ retain N 0 ε) (hv : 0 < v) (vs : v ≤ 1/(6*√(retain N 0 ε))) (noG : Bool) :
    let D := -v / side 1 v * B (retain N 0 ε)
    HasDerivAt (fun u => F4 (moving v u) noG N q ε) D 0 ∧ D < 0 ∧
      HasDerivAt (movingHull v) 0 0 := by
  have e : (fun u => F4 (moving v u) noG N q ε) =ᶠ[𝓝 0]
      fun u => path v u * B (retain N 0 ε) := by
    have t : ContinuousAt (fun u : ℝ => |u|) 0 := by fun_prop
    filter_upwards [t.eventually_lt (continuousAt_const (y := v/2)) (by simpa using half_pos hv)]
      with u hu
    exact F4_path hn hq he hs hv vs noG hu.le
  exact ⟨e.hasDerivAt_iff.mpr ((path_deriv v).mul_const _),
    mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_neg_of_pos hv)
      (by linarith [side_ge 1 v])) (B_pos hr),moving_hull_deriv hv⟩

theorem retain_nonempty_iff (hn : 0 < N) (b : ℕ) (ε : ℝ) :
    1 ≤ retain N b ε ↔ (2:ℝ)^(2*b)*ε^2 < 1 := by
  change 0 < ⌈(1-(2:ℝ)^(2*b)*ε^2)*N⌉₊ ↔ _
  rw [Nat.ceil_pos, mul_pos_iff_of_pos_right (by positivity : (0:ℝ) < N),sub_pos]
