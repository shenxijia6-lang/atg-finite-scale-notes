import Cost
import Mathlib.Tactic.IntervalCases

/-! The four-label endpoint path and the shortest-two-edges lower bound. -/
namespace ATGSupplement
open Matrix Real
open scoped Kronecker
noncomputable section

variable {N x y z : ℕ}

def uvw (u : Fin N → Fin x → Fin z → ℂ)
    (v : Fin N → Fin y → Fin z → ℂ)
    (w : Fin N → Fin x → Fin y → ℂ) : Prop :=
  ∀ i j k, (∑ s, ∑ a, ∑ b, u i a s * v j b s * w k a b) =
    if i=j ∧ j=k then 1 else 0

lemma Single.to_uvw (h : Single N x y z) :
    ∃ (u : Fin N → Fin x → Fin z → ℂ) (v : Fin N → Fin y → Fin z → ℂ)
      (w : Fin N → Fin x → Fin y → ℂ), uvw u v w := by
  obtain ⟨_,_,_,A,B,M,h⟩ := h
  refine ⟨(fun i a s => A i (a,s)), (fun j b s => B (b,s) j),
    (fun k a b => M (Pi.single k 1) a b), ?_⟩
  intro i j k
  have he := congrArg (fun W => W i j) (h (Pi.single k 1))
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply, Matrix.diagonal_apply, Pi.single_apply] at he
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at he
  rw [Finset.sum_comm] at he
  simp_rw [Finset.sum_mul] at he
  convert he using 1
  · apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro a _
    ring
  · split_ifs <;> simp_all

variable {u : Fin N → Fin x → Fin z → ℂ} {v : Fin N → Fin y → Fin z → ℂ}
    {w : Fin N → Fin x → Fin y → ℂ}

lemma uvw.swap (h : uvw u v w) : uvw v u (fun i b a => w i a b) := by
  intro j i k
  convert h i j k using 1
  · apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_comm]
    simp only [mul_comm (v j _ s) (u i _ s)]
  · split_ifs <;> simp_all

lemma uvw.rotate (h : uvw u v w) :
    uvw (fun j s b => v j b s) (fun k a b => w k a b) (fun i s a => u i a s) := by
  intro j k i
  convert h i j k using 1
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_comm]
    simp only [mul_assoc, mul_comm _ (u i _ s)]
  · split_ifs <;> simp_all

lemma uvw.full (h : uvw u v w) (he : y*z = N) : N ≤ x := by
  let P : Fin N → Matrix (Fin z) (Fin x) ℂ := fun i => of fun s a => u i a s
  let Q : Fin N → Matrix (Fin x) (Fin y) ℂ := fun j => of fun a b => w j a b
  let B : Matrix (Fin N) (Fin z × Fin y) ℂ := of fun j sb => v j sb.2 sb.1
  apply saturated_endpoint (he.symm.trans (Nat.mul_comm ..)) P Q B
  intro i k
  funext j
  change (∑ sb : Fin z × Fin y, v j sb.2 sb.1 * (P i * Q k) sb.1 sb.2) = _
  simp only [P,Q,Matrix.mul_apply,of_apply,Fintype.sum_prod_type,Finset.mul_sum]
  convert h i j k using 1
  · apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_comm]
    simp only [mul_left_comm (v j _ s) (u i _ s), mul_assoc]
  · split_ifs <;> simp_all


theorem width_product_four (h : Single 4 x y z) : 16 ≤ x*y*z := by
  have ⟨ha,hb,hc⟩ := h.cuts
  obtain ⟨u,v,w,hh⟩ := h.to_uvw
  have a : x*z=4 → 4 ≤ y := hh.swap.full
  have b : y*z=4 → 4 ≤ x := hh.full
  have c : x*y=4 → 4 ≤ z := hh.rotate.full
  by_contra! low
  have hx : x ≤ 3 := by nlinarith
  have hy : y ≤ 3 := by nlinarith
  have hz : z ≤ 3 := by nlinarith
  have hx2 : 2 ≤ x := by nlinarith
  have hy2 : 2 ≤ y := by nlinarith
  have hz2 : 2 ≤ z := by nlinarith
  interval_cases x <;> interval_cases y <;> interval_cases z <;> norm_num at *

/-- Normalize the longest edge to length one and order the other two lengths. -/
theorem four_bound {l r : ℝ} (hl : 0 < l) (hlr : l ≤ r) (hr : r ≤ 1)
    (h : Single 4 x y z) :
    (l+r) * log 4 ≤ cost l r x y z ∧
      (r < 1 → cost l r x y z ≤ (l+r) * log 4 → x=4 ∧ y=4 ∧ z=1) := by
  have hx := h.1
  have hy := h.2.1
  have hz := h.2.2.1
  have ⟨h1,h2,_⟩ := h.cuts
  have hp := width_product_four h
  have hp' : (4:ℝ)^2 ≤ (x:ℝ)*y*z := by exact_mod_cast hp
  have hyz : (4:ℝ) ≤ (y:ℝ)*z := by exact_mod_cast h2
  have a := Real.log_le_log (by positivity) hp'
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at a
  norm_num at a
  have b := Real.log_le_log (by positivity) hyz
  rw [Real.log_mul (by positivity) (by positivity)] at b
  have a' := mul_le_mul_of_nonneg_left a hl.le
  have b' := mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hlr)
  unfold cost
  constructor
  · linarith [mul_nonneg (sub_nonneg.mpr hr) (Real.log_natCast_nonneg z)]
  · intro hlt hc
    have hz1 : z=1 := by
      by_contra! hne
      have t := Real.log_pos (show (1:ℝ) < (z:ℝ) by exact_mod_cast (show 1 < z by omega))
      linarith [mul_pos (sub_pos.mpr hlt) t]
    subst z
    simp only [Nat.mul_one] at h1 h2
    simp only [Nat.cast_one, Real.log_one, add_zero] at hc
    have hu := Real.log_le_log (by norm_num) (show (4:ℝ) ≤ x by exact_mod_cast h1)
    have hv := Real.log_le_log (by norm_num) (show (4:ℝ) ≤ y by exact_mod_cast h2)
    have hrpos := hl.trans_le hlr
    refine ⟨?_, ?_, rfl⟩
    · by_contra! hz
      have t := Real.log_lt_log (by norm_num)
        (show (4:ℝ) < x by exact_mod_cast (show 4 < x by omega))
      linarith [mul_lt_mul_of_pos_left t hl, mul_le_mul_of_nonneg_left hv hrpos.le]
    · by_contra! hz
      have t := Real.log_lt_log (by norm_num)
        (show (4:ℝ) < y by exact_mod_cast (show 4 < y by omega))
      linarith [mul_lt_mul_of_pos_left t hrpos, mul_le_mul_of_nonneg_left hu hl.le]

theorem question_two (h : ℝ) (hp : 0<h) (hu : h<20/101) :
    let l := √((h/10)^2 + h^2)
    let r := √((1-h/10)^2 + h^2)
    Single 4 4 4 1 ∧ cost l r 4 4 1 = (l+r)*log 4 ∧
    ∀ x y z, Single 4 x y z →
      (l+r)*log 4 ≤ cost l r x y z ∧
      (cost l r x y z ≤ (l+r)*log 4 → x=4 ∧ y=4 ∧ z=1) := by
  intro l r
  have hl : 0<l := by unfold l; positivity
  have hlr : l≤r := Real.sqrt_le_sqrt (by nlinarith)
  have hr : r<1 := by
    have hs : r^2 = (1-h/10)^2 + h^2 := Real.sq_sqrt (by positivity)
    nlinarith [mul_pos hp (sub_pos.mpr hu)]
  refine ⟨tree_single (by decide), ?_, ?_⟩
  · simp only [cost,Nat.cast_one,Nat.cast_ofNat,Real.log_one]; ring
  · intro x y z hf
    have hw := four_bound hl hlr hr.le hf
    exact ⟨hw.1,hw.2 hr⟩

#print axioms ATGSupplement.four_bound
#print axioms ATGSupplement.question_two
end
end ATGSupplement

