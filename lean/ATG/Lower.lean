import ATG.Minimax
import ATG.Correlation

namespace ATG
open Real Filter Topology
noncomputable section
variable {N m b q d : ℕ} {ε a h : ℝ}

-- The companion to (L) obtained from (U) by using t₊ ≤ T.
theorem upper_bound (ha : 0 < a) (hb : a < 1) (hn : 1 ≤ N) (hm : 1 ≤ m)
    (he : 0 ≤ ε) (hs : ε < 1) (noG : Bool) :
    F3 a noG N m b q ε h ≤ Delta a h*(B N+18*√(B N)) := by
  rw [F3_eq ha hb hn hm he hs]
  have t := effective_size hn hm he hs
  have e := B_mono t.1 t.2
  exact ((triangle_upper ha hb hn hm he hs h noG).trans (min_le_right ..)).trans
    (mul_le_mul_of_nonneg_left (add_le_add e
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt e) (by norm_num))) (delta_positive a h).le)

theorem F3_lower (ha : 0 < a) (hb : a < 1) (hn : 1 ≤ N) (hm : 1 ≤ m) (hq : 1 ≤ q)
    (he : 0 ≤ ε) (hs : ε < 1) (noG : Bool)
    (ht : 0 < theta (alpha ε) (beta b q))
    (P : PlaneSpectrum a h) (external : Comparison81 P N) :
    Delta a h*(B N-B m) - loss a h N (alpha ε) (beta b q) ≤ F3 a noG N m b q ε h := by
  rw [F3_eq ha hb hn hm he hs]
  exact triangle_lower ha hb hn hm hq he hs noG ht P external

theorem F3_noG (ha : 0 < a) (hb : a < 1) (hn : 1 ≤ N) (hm : 1 ≤ m)
    (he : 0 ≤ ε) (hs : ε < 1) (P : PlaneSpectrum a h) (external : Comparison83 P N) :
    Delta a h*bits ((1-ε^2)*N/m) ≤ F3 a true N m b q ε h := by
  rw [F3_eq ha hb hn hm he hs]
  exact noG_lower ha hb hn hm he hs P external
