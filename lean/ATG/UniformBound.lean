import ATG.Lower

namespace ATG
open Real Filter Topology
noncomputable section

structure Budget where
  m : ℕ
  b : ℕ
  q : ℕ
  ε : ℝ
  hm : 1 ≤ m
  hq : 1 ≤ q
  he : 0 ≤ ε
  hs : ε < 1

def Budget.cost (p : Budget) (a h : ℝ) (N : ℕ) (noG : Bool) :=
  F3 a noG N p.m p.b p.q p.ε h

def Budget.ratio (p : Budget) := (p.b:ℝ)/p.q

theorem Budget.beta_le (p : Budget) : beta p.b p.q ≤ p.ratio :=
  div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (show 0 < p.q from p.hq))
    (by simp)

variable {a h H : ℝ}

theorem side_linear (ha : 0 ≤ a) (h : ℝ) : side a h ≤ a+|h| := by
  rw [side,sqrt_le_iff]
  exact ⟨by positivity,by nlinarith [sq_abs h,mul_nonneg ha (abs_nonneg h)]⟩

theorem delta_linear (ha : 0 < a) (hb : a < 1) (h : ℝ) : delta a h ≤ |h| := by
  unfold delta
  linarith [side_linear ha.le h,side_linear (sub_pos.mpr hb).le h]

-- A single error envelope works simultaneously for every position.
def envelope (H T M x y : ℝ) :=
  (1+H)*(M + ((x+y)*T+2)/theta x y + 18*√T)

theorem loss_le {N : ℕ} (hn : 0 < N) (ha : 0 < a) (hb : a < 1) (hh : |h| ≤ H)
    {x y X Y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hX : x ≤ X) (hY : y ≤ Y)
    (ht : 0 < theta X Y) :
    loss a h N x y ≤ (1+H)*(((X+Y)*B N+2)/theta X Y) := by
  have hH := (abs_nonneg h).trans hh
  have hd := (delta_linear ha hb h).trans hh
  have d0 := (coefficients ha hb h).1
  have dp := (delta_positive a h).le
  have ds : Delta a h ≤ 1+H := by unfold Delta; linarith
  have t : theta X Y ≤ theta x y := by unfold theta; linarith
  have e := (entropy_bound hx hy (ht.le.trans t)).trans B_three
  have e0 := entropy_nn hx hy (ht.le.trans t)
  have bn := B_nn hn
  have l := mul_le_mul (add_le_add hX hY)
    (mul_le_mul_of_nonneg_right (show delta a h ≤ 1+H by linarith) bn)
    (mul_nonneg d0 bn) (add_nonneg (hx.trans hX) (hy.trans hY))
  have r := mul_le_mul ds e e0 (by linarith)
  unfold loss
  rw [← mul_div_assoc]
  apply (div_le_div_of_nonneg_left (by positivity) ht t).trans
  exact div_le_div_of_nonneg_right (by linarith) ht.le

-- The finite estimate (L). Both forms of 8.1 are specialized to this
-- statement before applying the same numerical argument.
def Budget.lowerAt (p : Budget) (a h : ℝ) (N : ℕ) (noG : Bool) :=
  0 < theta (alpha p.ε) (beta p.b p.q) →
    Delta a h * (B N-B p.m) - loss a h N (alpha p.ε) (beta p.b p.q) ≤ p.cost a h N noG

theorem Budget.lower_three (p : Budget) {N : ℕ} (hn : 1 ≤ N) (ha : 0 < a) (hb : a < 1)
    (P : PlaneSpectrum a h) (input : Comparison81 P N) (noG : Bool) :
    p.lowerAt a h N noG :=
  fun ht => F3_lower ha hb hn p.hm p.hq p.he p.hs noG ht P input

theorem Budget.uniform_of_lower (p : Budget) {N : ℕ} (hn : 1 ≤ N)
    (ha : 0 < a) (hb : a < 1) (hh : |h| ≤ H)
    {E Y M : ℝ} (he : p.ε ≤ E) (hy : p.ratio ≤ Y) (hm : B p.m ≤ M)
    (ht : 0 < theta (alpha E) Y) (noG : Bool) (input : p.lowerAt a h N noG) :
    |p.cost a h N noG - Delta a h * B N| ≤ envelope H (B N) M (alpha E) Y := by
  have x := alpha_mono p.he he
  have y := p.beta_le.trans hy
  have t : 0 < theta (alpha p.ε) (beta p.b p.q) := by unfold theta at *; linarith
  have hH := (abs_nonneg h).trans hh
  have d := (delta_linear ha hb h).trans hh
  have l : Delta a h ≤ 1+H := by unfold Delta; linarith
  have pX := alpha_nonneg (p.he.trans he)
  have pY := (beta_nonneg p.b p.q).trans y
  have pM := (B_nn p.hm).trans hm
  have bn := B_nn hn
  have main := loss_le hn ha hb hh (alpha_nonneg p.he) (beta_nonneg p.b p.q) x y ht
  have lo := input t
  unfold Budget.cost at lo
  have up := upper_bound (b := p.b) (q := p.q) (h := h) ha hb hn p.hm p.he p.hs noG
  unfold Budget.cost envelope
  rw [abs_sub_le_iff]
  constructor
  · have e : 0 ≤ (1+H)*(M + ((alpha E+Y)*B N+2)/theta (alpha E) Y) := by positivity
    linarith [mul_le_mul_of_nonneg_right l (sqrt_nonneg (B N))]
  · have e : 0 ≤ (1+H)*√(B N) := by positivity
    linarith [mul_le_mul l hm (B_nn p.hm) (by linarith)]

theorem Budget.uniform_bound (p : Budget) {N : ℕ} (hn : 1 ≤ N)
    (ha : 0 < a) (hb : a < 1) (hh : |h| ≤ H)
    {E Y M : ℝ} (he : p.ε ≤ E) (hy : p.ratio ≤ Y) (hm : B p.m ≤ M)
    (ht : 0 < theta (alpha E) Y) (P : PlaneSpectrum a h) (input : Comparison81 P N) (noG : Bool) :
    |p.cost a h N noG - Delta a h * B N| ≤ envelope H (B N) M (alpha E) Y :=
  p.uniform_of_lower hn ha hb hh he hy hm ht noG (p.lower_three hn ha hb P input noG)
