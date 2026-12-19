import ATG.Effective
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace ATG
open Real Set Filter Topology
noncomputable section

def alpha (ε : ℝ) := bits (1+3*ε)
def beta (b q : ℕ) := (b:ℝ)/(b+q)
def theta (x y : ℝ) := 1-x-y
def entropy (x y : ℝ) := (negMulLog (theta x y)+negMulLog x+negMulLog y)/log 2

theorem alpha_nonneg {ε : ℝ} (he : 0 ≤ ε) : 0 ≤ alpha ε :=
  div_nonneg (log_nonneg (by linarith)) ln2pos.le
theorem alpha_mono {ε η : ℝ} (he : 0 ≤ ε) (h : ε ≤ η) : alpha ε ≤ alpha η :=
  bits_mono (by positivity) (by linarith)
theorem beta_nonneg (b q : ℕ) : 0 ≤ beta b q := by unfold beta; positivity

variable {x y z : ℝ}

theorem entropy_nn (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ theta x y) :
    0 ≤ entropy x y := by
  unfold entropy
  apply div_nonneg _ ln2pos.le
  unfold theta at *
  exact add_nonneg (add_nonneg (negMulLog_nonneg ht (by linarith))
    (negMulLog_nonneg hx (by linarith))) (negMulLog_nonneg hy (by linarith))

theorem entropy_term {s : ℝ} (hs : 0 ≤ s) : negMulLog s ≤ 1/3 - s + s * log 3 := by
  rcases hs.eq_or_lt with e|h
  · subst s; simp
  have t := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (show 0 < 1/(3*s) by positivity)) h.le
  rw [log_div (by norm_num) (by positivity),log_one,log_mul (by norm_num) h.ne',
    mul_sub s (1/(3*s)) 1,show s*(1/(3*s)) = 1/3 by field_simp] at t
  unfold negMulLog
  linarith

theorem entropy_bound (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ theta x y) :
    entropy x y ≤ B 3 := by
  unfold B bits entropy
  rw [Nat.cast_ofNat]
  apply div_le_div_of_nonneg_right _ ln2pos.le
  have z := entropy_term ht
  unfold theta at *
  linarith [entropy_term hx,entropy_term hy]

theorem entropy_deriv (hx : 0 < x) (ht : 0 < theta x y) :
    HasDerivAt (fun t => entropy t y/theta t y)
      ((-(1-y)*bits x-y*bits y)/(theta x y)^2) x := by
  have hd : HasDerivAt (fun t => theta t y) (-1) x := by
    simpa [theta] using (((hasDerivAt_id' x).const_sub 1).sub_const y)
  have h := (((((hasDerivAt_negMulLog ht.ne').comp x hd).add
    (hasDerivAt_negMulLog hx.ne')).add_const (negMulLog y)).div_const (log 2)).div hd ht.ne'
  convert h using 1 <;> try rfl
  simp only [Function.comp_apply, Pi.add_apply,negMulLog,theta,bits]
  ring

theorem entropy_ratio_mono (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : x ≤ z) (ht : 0 < theta z y) :
    entropy x y / theta x y ≤ entropy z y / theta z y := by
  have pos (s : ℝ) (h : s ≤ z) : 0 < theta s y := by unfold theta at *; linarith
  have mono : MonotoneOn (fun s => entropy s y / theta s y) (Icc 0 z) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s =>
      (-(1-y)*bits s-y*bits y)/(theta s y)^2) (convex_Icc ..)
    · apply ContinuousOn.div
      · unfold entropy theta; fun_prop
      · unfold theta; fun_prop
      · exact fun s h => (pos s h.2).ne'
    · rw [interior_Icc]
      exact fun s h => (entropy_deriv h.1 (pos s h.2.le)).hasDerivWithinAt
    · rw [interior_Icc]
      intro s h
      obtain ⟨h0,h1⟩ := h
      have l : z+y < 1 := by unfold theta at ht; linarith
      have e : bits s ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (log_nonpos h0.le (by linarith)) ln2pos.le
      have f : bits y ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (log_nonpos hy (by linarith)) ln2pos.le
      exact div_nonneg (sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hy f).trans
        (mul_nonneg_of_nonpos_of_nonpos (by linarith) e))) (sq_nonneg _)
  exact mono ⟨hx,hz⟩ ⟨hx.trans hz,le_rfl⟩ hz

theorem loss_ratio_mono (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : x ≤ z) (ht : 0 < theta z y)
    {D W : ℝ} (hd : 0 ≤ D) (hw : 0 ≤ W) :
    ((x+y)*D+W*entropy x y)/theta x y ≤ ((z+y)*D+W*entropy z y)/theta z y := by
  have l : theta z y ≤ theta x y := by unfold theta; linarith
  rw [add_div,add_div,mul_div_assoc W, mul_div_assoc W]
  exact add_le_add ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith : x+y ≤ z+y) hd) (ht.le.trans l)).trans
    (div_le_div_of_nonneg_left (by have := hx.trans hz; positivity) ht l))
    (mul_le_mul_of_nonneg_left (entropy_ratio_mono hx hy hz ht) hw)
