import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace ATG
open Real
noncomputable section

-- K ≤ g is the universal property of the integer minimum.
structure Cap (K x y z : ℕ) : Prop where
  k : 0 < K
  x0 : 0 < x
  y0 : 0 < y
  z0 : 0 < z
  bound : ∀ j : ℕ, j ≤ x → j ≤ z → K ≤ (x-j)*(z-j)+j*y

variable {K x y z : ℕ}

theorem Cap.cuts (c : Cap K x y z) :
    K ≤ x*z ∧ K ≤ y*z ∧ K ≤ x*y := by
  have h := c.bound (min x z) (min_le_left ..) (min_le_right ..)
  have b : K ≤ min x z * y := by
    rcases le_total x z with t|t
    · simpa [min_eq_left t] using h
    · simpa [min_eq_right t] using h
  exact ⟨by simpa using c.bound 0 (by omega) (by omega),
    by rw [mul_comm]; exact b.trans (Nat.mul_le_mul_right _ (min_le_right ..)),
    b.trans (Nat.mul_le_mul_right _ (min_le_left ..))⟩

theorem halfPenalty (hz : 2 ≤ z) : z*z ≤ 5*(z/2*(z-z/2)) := by
  let j := z/2
  change z*z ≤ 5*(j*(z-j))
  have hj : 1 ≤ j := by dsimp [j]; omega
  rcases show z = j+j ∨ z = j+j+1 by dsimp [j]; omega with e|e
  · rw [show z-j = j by omega, e]; nlinarith
  · rw [show z-j = j+1 by omega, e]; nlinarith

theorem half_floor (z : ℕ) : z/2*(z-z/2) = z^2/4 := by
  let i := z/2
  change i*(z-i) = _
  rcases show z = i+i ∨ z = i+i+1 by unfold i; omega with e|e
  · rw [show z-i = i by omega,e]
    symm
    apply Nat.div_eq_of_lt_le <;> nlinarith
  · rw [show z-i = i+1 by omega,e]
    symm
    apply Nat.div_eq_of_lt_le <;> nlinarith

theorem Cap.floor_test (c : Cap K x y z) (h : z ≤ 2*x) :
    K + z^2/4 ≤ max (x*z) (y*z) := by
  rw [← half_floor]
  let j := z/2
  have jx : j ≤ x := by unfold j; omega
  have jz : j ≤ z := by unfold j; omega
  have p := c.bound j jx jz
  have e := congrArg (fun n => n*(z-j)) (Nat.sub_add_cancel jx)
  rw [add_mul] at e
  change K+j*(z-j) ≤ _
  calc
    _ ≤ x*(z-j)+j*y := by omega
    _ ≤ max x y*(z-j)+j*max x y := by gcongr <;> simp
    _ = _ := by
      rw [mul_comm j,← mul_add,Nat.sub_add_cancel jz]
      rcases le_total x y with t|t
      · rw [max_eq_right t,max_eq_right (Nat.mul_le_mul_right z t)]
      · rw [max_eq_left t,max_eq_left (Nat.mul_le_mul_right z t)]

theorem Cap.penalty (c : Cap K x y z) (hz : 2 ≤ z) :
    5*K + z*z ≤ 5*max (x*z) (y*z) ∨ 2*K ≤ y*z := by
  by_cases h : z ≤ 2*x
  · left
    have v := c.floor_test h
    rw [← half_floor] at v
    have w := halfPenalty hz
    omega
  · right
    nlinarith [c.cuts.2.2, Nat.mul_le_mul_left y (show 2*x ≤ z by omega)]

theorem selectTerm {m R : ℕ} (hm : 0 < m) (g : Fin m → ℕ)
    (budget : R ≤ ∑ i, g i) :
    ∃ i, ⌈(R : ℝ) / m⌉₊ ≤ g i := by
  by_contra! h
  haveI : NeZero m := ⟨hm.ne'⟩
  have e : (∑ i, (g i : ℝ)) < ∑ _i : Fin m, (R : ℝ) / m := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro i _
    exact Nat.lt_ceil.mp (h i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ (show (m : ℝ) ≠ 0 by positivity)] at e
  exact (not_lt_of_ge budget) (by exact_mod_cast e)

def bits (r : ℝ) := log r / log 2
def B (n : ℕ) := bits n

theorem ln2 : 1/2 ≤ log 2 ∧ log 2 ≤ 1 := by
  have h := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [log_inv] at h
  constructor <;> linarith [log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num)]

theorem ln2pos : 0 < log 2 := by linarith [ln2.1]

theorem bits_le {r : ℝ} (hr : 0 < r) : bits r ≤ r := by
  apply (div_le_iff₀ ln2pos).mpr
  have h := log_le_sub_one_of_pos (show 0 < r/2 by positivity)
  rw [log_div hr.ne' (by norm_num)] at h
  nlinarith [ln2.1, ln2.2]

theorem bits_mul {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    bits (r*s) = bits r + bits s := by
  unfold bits
  rw [log_mul hr.ne' hs.ne', add_div]

theorem bits_div {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    bits (r/s) = bits r - bits s := by
  unfold bits
  rw [log_div hr.ne' hs.ne', sub_div]

theorem bits_mono {r s : ℝ} (hr : 0 < r) (h : r ≤ s) : bits r ≤ bits s :=
  div_le_div_of_nonneg_right (log_le_log hr h) ln2pos.le

@[simp] theorem B_one : B 1 = 0 := by simp [B, bits]
theorem B_pos (hx : 1 < x) : 0 < B x :=
  div_pos (log_pos (by exact_mod_cast hx)) ln2pos
theorem B_mono (hx : 0 < x) (h : x ≤ y) : B x ≤ B y :=
  bits_mono (by positivity) (by exact_mod_cast h)
theorem B_nn (hx : 0 < x) : 0 ≤ B x := B_one ▸ B_mono (by decide : 0 < 1) hx
theorem B_mul (hx : 0 < x) (hy : 0 < y) : B (x*y) = B x + B y := by
  unfold B
  rw [Nat.cast_mul, bits_mul (by positivity) (by positivity)]

def gap (K x z : ℕ) := B x + B z - B K

theorem gap_nn (hk : 0 < K) (hx : 0 < x) (hz : 0 < z) (h : K ≤ x*z) :
    0 ≤ gap K x z := by
  have t := B_mono hk h
  rw [B_mul hx hz] at t
  exact sub_nonneg.mpr t

theorem Cap.gaps (c : Cap K x y z) :
    0 ≤ gap K x z ∧ 0 ≤ gap K y z ∧
    2*B z - B K ≤ gap K x z + gap K y z := by
  obtain ⟨a,b,d⟩ := c.cuts
  refine ⟨gap_nn c.k c.x0 c.z0 a, gap_nn c.k c.y0 c.z0 b, ?_⟩
  have t := B_mono c.k d
  rw [B_mul c.x0 c.y0] at t
  unfold gap
  linarith

def rho (K z : ℕ) := (z:ℝ)^2/K

theorem gap_log (hk : 0 < K) (hx : 0 < x) (hz : 0 < z) :
    gap K x z = bits ((x:ℝ)*z/K) := by
  rw [bits_div (by positivity) (by positivity),bits_mul (by positivity) (by positivity)]
  rfl

theorem rho_log (hk : 0 < K) (hz : 0 < z) :
    bits (rho K z) = 2*B z-B K := by
  rw [rho, bits_div (by positivity) (by positivity), pow_two, bits_mul (by positivity) (by positivity)]
  unfold B
  ring

theorem log_chord {w : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1) : w ≤ bits (1+w) := by
  have t := strictConcaveOn_log_Ioi.concaveOn.2 (show (1:ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (2:ℝ) ∈ Set.Ioi 0 by norm_num) (sub_nonneg.mpr hu) hw (by ring)
  simp only [smul_eq_mul,log_one] at t
  rw [show (1-w)*1+w*2 = 1+w by ring] at t
  exact (le_div_iff₀ ln2pos).mpr (by linarith)

theorem bits_small {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) :
    w/2 ≤ bits (1+w) :=
  (half_le_self hw).trans (log_chord hw hw')

theorem Cap.extra_log (c : Cap K x y z) (hz : 2 ≤ z) :
    bits (1+min (rho K z/5) 1) ≤ gap K x z + gap K y z ∧
      min (rho K z) 1 / 10 ≤ bits (1+min (rho K z/5) 1) := by
  have hk := c.k
  have kp : (0:ℝ) < K := by positivity
  let w := min (rho K z/5) 1
  have hw : 0 ≤ w := by unfold w rho; positivity
  have u : w ≤ 1 := min_le_right ..
  have p : w ≤ rho K z/5 := min_le_left ..
  have e : (1+w)*K ≤ (↑(max (x*z) (y*z)) : ℝ) := by
    rcases c.penalty hz with t|t
    · have a : 5*(K:ℝ) + z*z ≤ 5*(↑(max (x*z) (y*z)) : ℝ) := by exact_mod_cast t
      have b := (le_div_iff₀ kp).mp ((le_div_iff₀ (show (0:ℝ) < 5 by norm_num)).mp p)
      nlinarith
    · have a : 2*(K:ℝ) ≤ (↑(max (x*z) (y*z)) : ℝ) := by exact_mod_cast t.trans (le_max_right ..)
      nlinarith
  constructor
  · have r := bits_mono (by positivity) e
    rw [bits_mul (by positivity) kp] at r
    change bits (1+w) + B K ≤ B (max (x*z) (y*z)) at r
    obtain ⟨l,b,_⟩ := c.gaps
    change bits (1+w) ≤ _
    unfold gap at *
    rcases le_total (x*z) (y*z) with a|a
    · rw [max_eq_right a,B_mul c.y0 c.z0] at r; linarith
    · rw [max_eq_left a,B_mul c.x0 c.z0] at r; linarith
  · apply le_trans _ (log_chord hw u)
    have r : 0 ≤ rho K z := by unfold rho; positivity
    unfold w
    apply le_min
    · linarith [min_le_left (rho K z) 1]
    · linarith [min_le_right (rho K z) 1]

theorem Cap.excess (c : Cap K x y z) (hz : 2 ≤ z) :
    min ((z : ℝ)^2 / K) 1 / 10 ≤ gap K x z + gap K y z :=
  (c.extra_log hz).2.trans (c.extra_log hz).1


theorem Cap.min_cut (c : Cap K x y z) : K ≤ min x z * y := by
  have h := c.bound (min x z) (min_le_left ..) (min_le_right ..)
  rcases le_total x z with t|t
  · simpa [min_eq_left t] using h
  · simpa [min_eq_right t] using h

theorem Cap.floor_chain (c : Cap K x y z) (hz : 2 ≤ z) (h : z ≤ 2*x) :
    let j := z/2
    K ≤ x*(z-j)+j*y-j*(z-j) ∧
    x*(z-j)+j*y-j*(z-j) ≤ max (x*z) (y*z) - z^2/4 ∧
    z^2 ≤ 5*(z^2/4) := by
  intro j
  have jx : j ≤ x := by unfold j; omega
  have jz : j ≤ z := by unfold j; omega
  have u : x*(z-j)+j*y = (x-j)*(z-j)+j*y+j*(z-j) := by
    have e := congrArg (fun n => n*(z-j)) (Nat.sub_add_cancel jx)
    rw [add_mul] at e
    omega
  refine ⟨by rw [u,Nat.add_sub_cancel]; exact c.bound j jx jz,?_,?_⟩
  · rw [← half_floor]
    apply Nat.sub_le_sub_right
    calc
      _ ≤ max x y*(z-j)+j*max x y := by gcongr <;> simp
      _ = _ := by
        rw [mul_comm j,← mul_add,Nat.sub_add_cancel jz]
        rcases le_total x y with t|t
        · rw [max_eq_right t,max_eq_right (Nat.mul_le_mul_right z t)]
        · rw [max_eq_left t,max_eq_left (Nat.mul_le_mul_right z t)]
  · rw [← half_floor,pow_two]
    exact halfPenalty hz

theorem Cap.large_width (c : Cap K x y z) (h : 2*x < z) :
    2*K ≤ 2*(x*y) ∧ 2*(x*y) < y*z :=
  ⟨Nat.mul_le_mul_left _ c.cuts.2.2,by
    rw [← mul_assoc, mul_comm y z]
    exact Nat.mul_lt_mul_of_pos_right h c.y0⟩

theorem max_bits_ratio :
    IsGreatest ((fun w : ℝ => bits w / w) '' Set.Ici 1) (1/(exp 1 * log 2)) ∧
    1/(exp 1 * log 2) < 1 := by
  have t := add_one_lt_exp (show (1:ℝ) ≠ 0 by norm_num)
  have e := exp_pos 1
  have p := ln2pos
  refine ⟨⟨⟨exp 1,show 1 ≤ exp 1 by linarith,?_⟩,?_⟩,?_⟩
  · change bits (exp 1) / exp 1 = _
    unfold bits
    rw [log_exp]
    field_simp
  · rintro _ ⟨w,hw,rfl⟩
    have a : 0 < w := lt_of_lt_of_le zero_lt_one hw
    have b := log_le_sub_one_of_pos (show 0 < w/exp 1 by positivity)
    rw [log_div a.ne' e.ne',log_exp] at b
    have k := (le_div_iff₀ e).mp (show log w ≤ w/exp 1 by linarith)
    unfold bits
    field_simp
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith [ln2.1]

theorem Cap.both_excess (c : Cap K x y z) (hz : 2 ≤ z) :
    max (bits (rho K z)) (min (rho K z) 1/10) ≤ gap K x z + gap K y z := by
  rw [rho_log c.k c.z0]
  exact max_le c.gaps.2.2 (c.excess hz)

theorem Cap.bridge_small (c : Cap K x y z) (hz : 2 ≤ z) (ht : (z:ℝ)^2 ≤ K) :
    B z ≤ z ∧ (z:ℝ) ≤ z^2/2 ∧ (z:ℝ)^2/2 ≤ 6/10*z^2 ∧
    6/10*(z:ℝ)^2 ≤ 6*K*(gap K x z + gap K y z) := by
  have hk : (0:ℝ) < K := by exact_mod_cast c.k
  have j : (2:ℝ) ≤ z := by exact_mod_cast hz
  have t := c.excess hz
  rw [min_eq_left ((div_le_one hk).mpr ht)] at t
  have b : (z:ℝ)^2 ≤ (gap K x z + gap K y z)*(K*10) := by
    rw [← div_le_iff₀ (by positivity : (0:ℝ) < K*10),← div_div]
    exact t
  exact ⟨bits_le (by linarith),by nlinarith,by nlinarith,by linarith⟩

theorem Cap.bridge_large (c : Cap K x y z) (hz : 2 ≤ z) (ht : (K:ℝ) ≤ (z:ℝ)^2) :
    let U := gap K x z + gap K y z
    1/10 ≤ U ∧ 2*B z ≤ B K + U ∧ B K + U ≤ K + U ∧ K + U ≤ 11*K*U := by
  intro U
  have hk : (1:ℝ) ≤ K := by exact_mod_cast c.k
  have kp : (0:ℝ) < K := by linarith
  have t := c.excess hz
  rw [min_eq_right ((one_le_div kp).mpr ht)] at t
  unfold U
  exact ⟨t,by linarith [c.gaps.2.2],add_le_add_left (bits_le kp) _,by nlinarith⟩

theorem Cap.bridge (c : Cap K x y z) :
    B z ≤ 6*K*(gap K x z + gap K y z) := by
  have zz := c.z0
  have nn := add_nonneg c.gaps.1 c.gaps.2.1
  rcases eq_or_ne z 1 with e|e
  · subst z; rw [B_one]
    exact mul_nonneg (by positivity) nn
  have hz : 2 ≤ z := by omega
  rcases le_total ((z:ℝ)^2) K with t|t
  · obtain ⟨a,b,d,f⟩ := c.bridge_small hz t
    exact a.trans (b.trans (d.trans f))
  · obtain ⟨_,a,b,d⟩ := c.bridge_large hz t
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) K) nn]
