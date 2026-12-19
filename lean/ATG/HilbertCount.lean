import ATG.Sections
import ATG.Count
import Mathlib.Analysis.SpecificLimits.Basic

/-! For a cumulative degree count the extra common factor is 1/(1-s).
We use finite partial sums, then take their limit after comparison. -/
namespace ATG
open Finset Submodule Module Filter Topology
noncomputable section

def countLe {X : Type} [Fintype X] (w : X → ℕ) (k : ℕ) : ℝ :=
  ↑(univ.filter (fun i => w i ≤ k)).card

theorem weight_window (s : ℝ) (w n : ℕ) :
    (1-s)*(∑ k ∈ range n, if w ≤ k then s^k else 0) =
      if w < n then s^w - s^n else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih,pow_succ]
    rcases lt_trichotomy w n with h|h|h
    · rw [if_pos h,if_pos h.le,if_pos (by omega : w < n+1)]; ring
    · subst n; simp; ring
    · simp [h.not_gt,h.not_ge]

theorem count_series {X : Type} [Fintype X] (w : X → ℕ) (s : ℝ) (n : ℕ) :
    (1-s)*discount s n (countLe w) =
      ∑ x, if w x < n then s^(w x)-s^n else 0 := by
  simp only [discount,countLe,← sum_boole, sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun i _ => weight_window s (w i) n

variable {D I P K : Type} [Fintype D] [Fintype I] [Fintype P] [CommRing K] [Algebra ℂ K]
  {s : ℝ}

theorem weight_product (I X : Type) [Fintype I] [DecidableEq I] [Fintype X]
    (f : X → ℕ) (s : ℝ) :
    (∑ g : I → X, s^(∑ i, f (g i))) = (∑ x, s^(f x))^Fintype.card I := by
  have h := Fintype.prod_sum (κ := fun _ : I => X) (fun _ x => s^(f x))
  simp only [prod_const,card_univ,prod_pow_eq_pow_sum] at h
  exact h.symm

def freeWt {n : ℕ} (a : D → Fin (n+1)) := wt (fun i => (a i).val)

theorem free_count_le [DecidableEq D] {x : D → K} (hx : AlgebraicIndependent ℂ x)
    {L : Submodule ℂ K} (h1 : (1:K) ∈ L) (lin : ∀ i, x i ∈ L)
    (fin : ∀ n : ℕ, Module.Finite ℂ ↥(L^n)) (n k : ℕ) :
    countLe (freeWt (D := D) (n := n)) k ≤ hilbert L ⊥ k := by
  classical
  let A := {a : D → Fin (n+1) // freeWt a ≤ k}
  let b := fun a : A => mon x (fun i => (a.val i).val)
  have h : LinearIndependent ℂ b := (independent_powers hx n).comp Subtype.val Subtype.val_injective
  have sub : span ℂ (Set.range b) ≤ L^k := by
    apply span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact (pow_le_pow_right₀ (one_le.mpr h1) a.property) (mon_power x lin _)
  haveI := fin k
  have t := finrank_mono sub
  rw [finrank_span_eq_card h] at t
  have r : relations L ⊥ k = ⊥ := by cases k <;> simp [relations]
  unfold hilbert countLe
  rw [r,finrank_bot,Nat.cast_zero,sub_zero,← Fintype.card_subtype]
  exact Nat.cast_le.mpr t

theorem free_lower [DecidableEq D] (hs : 0 ≤ s) (hs' : s < 1) (n : ℕ) :
    let m := Fintype.card D*n+(n+1)
    (1-s^(n+1)) * (∑ i ∈ range (n+1),s^i)^Fintype.card D ≤
      (1-s)*discount s m (countLe (freeWt (D := D) (n := n))) := by
  intro m
  have e : (∑ a : D → Fin (n+1), s^freeWt a) =
      (∑ i ∈ range (n+1),s^i)^Fintype.card D := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => s^i)]
    exact weight_product D (Fin (n+1)) Fin.val s
  rw [count_series,← e,mul_sum]
  apply sum_le_sum
  intro a _
  have r : freeWt a ≤ Fintype.card D*n := by
    unfold freeWt wt
    simpa using sum_le_card_nsmul univ (fun i => (a i).val) n
      (fun i _ => Nat.le_of_lt_succ (a i).isLt)
  have l : freeWt a+(n+1) ≤ m := Nat.add_le_add_right r _
  rw [if_pos (by omega : freeWt a < m)]
  have h := pow_le_pow_of_le_one hs hs'.le l
  rw [pow_add s (freeWt a)] at h
  linarith

abbrev ChoiceDeg (n : ℕ) := Fin (n+1) ⊕ Fin n

def leftDeg {n : ℕ} : ChoiceDeg n → ℕ
  | .inl i => i.val
  | .inr _ => 0

def rightDeg {n : ℕ} : ChoiceDeg n → ℕ
  | .inl _ => 0
  | .inr i => i.val+1

def goodWt {n : ℕ} (c : I → ChoiceDeg n) :=
  ∑ i, leftDeg (c i) + ∑ i, rightDeg (c i)

theorem good_upper [DecidableEq I] (hs : 0 ≤ s) (hs' : s < 1) (n : ℕ) :
    (1-s)*discount s n (countLe (goodWt (I := I) (n := n))) ≤
      ((1+s)/(1-s))^Fintype.card I := by
  rw [count_series]
  apply le_trans (b := ∑ a : I → ChoiceDeg n, s^goodWt a)
  · apply sum_le_sum
    intro a _
    split <;> linarith [show 0 ≤ s^n by positivity,show 0 ≤ s^goodWt a by positivity]
  let w := fun c : ChoiceDeg n => leftDeg c + rightDeg c
  have e : (∑ a : I → ChoiceDeg n, s^goodWt a) = (∑ c, s^w c)^Fintype.card I := by
    simpa only [w,goodWt,sum_add_distrib] using weight_product I _ w s
  rw [e]
  apply pow_le_pow_left₀ (sum_nonneg fun _ _ => pow_nonneg hs _)
  rw [Fintype.sum_sum_type]
  simp only [w,leftDeg,rightDeg,add_zero,zero_add,pow_succ,← sum_mul,
    Fin.sum_univ_eq_sum_range (fun i => s^i)]
  apply (le_div_iff₀ (sub_pos.mpr hs')).mpr
  rw [add_mul,geom_sum_mul_neg,mul_right_comm _ s,geom_sum_mul_neg]
  nlinarith [show 0 ≤ s^(n+1) by positivity,show 0 ≤ s^n*s by positivity]
