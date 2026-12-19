import Cost
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The b=q=1 half-unit question, with integer numerators. -/
namespace ATGSupplement
open Matrix
open scoped Kronecker
noncomputable section
abbrev Three := Fin 3
abbrev Triple := Three × Three × Three

lemma odd_det_small {n : ℕ} (hn : n=2 ∨ n=3) (W : Matrix (Fin n) (Fin n) ℤ)
    (diag : ∀ i, Odd (W i i)) (off : ∀ i j, i ≠ j → Even (W i j)) :
    Odd W.det := by
  rcases hn with rfl | rfl
  · rw [Matrix.det_fin_two]
    exact ((diag 0).mul (diag 1)).sub_even ((off 0 1 (by decide)).mul_right _)
  · rw [Matrix.det_fin_three]
    apply Odd.sub_even
    · apply Odd.add_even
      · apply Odd.add_even
        · apply Odd.sub_even
          · apply Odd.sub_even
            · exact ((diag 0).mul (diag 1)).mul (diag 2)
            · exact (off 2 1 (by decide)).mul_left _
          · exact ((off 0 1 (by decide)).mul_right _).mul_right _
        · exact (off 2 0 (by decide)).mul_left _
      · exact (off 2 1 (by decide)).mul_left _
    · exact (off 2 0 (by decide)).mul_left _

lemma small_diagonal_error {n : ℕ} (hn : n=2 ∨ n=3)
    (T : Matrix (Fin n) (Fin n) ℂ) (G L : Fin n → Fin n → ℤ)
    (ht : ∀ i j, T i j = (if i=j then 1 else 0) - 2*(G i j : ℂ) - (L i j : ℂ)/2)
    (hl : ∀ i, (L i i)^2 ≤ 1)
    (hoff : ∀ i j, i ≠ j → L i j = 0) : n ≤ T.rank := by
  let w := fun i => if L i i = 0 then (1:ℤ) else 2
  let W : Matrix (Fin n) (Fin n) ℤ :=
    of fun i j => w i * ((if i=j then 1 else 0) - 2*G i j) - L i j
  have hd (i) : Odd (W i i) := by
    have h1 := hl i
    have h2 : L i i = 0 ∨ L i i = 1 ∨ L i i = -1 := by
      have a : -1 ≤ L i i := by nlinarith
      have b : L i i ≤ 1 := by nlinarith
      omega
    rcases h2 with h|h|h
    · refine ⟨-G i i, ?_⟩; simp [W,w,h]; ring
    · refine ⟨-2 * G i i, ?_⟩; simp [W,w,h]; ring
    · refine ⟨1-2 * G i i, ?_⟩; simp [W,w,h]
  have he (i j) (hij : i ≠ j) : Even (W i j) := by
    refine ⟨-w i * G i j, ?_⟩
    simp [W, hij, hoff i j hij]
    ring
  have hdet := odd_det_small hn W hd he
  have hne : W.det ≠ 0 := by obtain ⟨k,hk⟩ := hdet; omega
  have hu : IsUnit ((Int.castRingHom ℂ).mapMatrix W) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det, isUnit_iff_ne_zero]
    simpa using hne
  have heq : (Int.castRingHom ℂ).mapMatrix W =
      diagonal (fun i => (w i : ℂ)) * T := by
    ext i j
    rw [Matrix.diagonal_mul, ht]
    by_cases h : i = j
    · subst j
      by_cases hl0 : L i i = 0
      · simp [W,w,hl0]
      · simp [W,w,hl0]; ring
    · simp [W,h,hoff i j h]
  have hr := Matrix.rank_of_isUnit _ hu
  rw [heq, Fintype.card_fin] at hr
  exact hr.symm.le.trans (Matrix.rank_mul_le_right ..)

lemma one_bad_row (T : Matrix Three Three ℂ) (G L : Three → Three → ℤ)
    (ht : ∀ i j, T i j = (if i=j then 1 else 0) - 2*(G i j : ℂ) - (L i j : ℂ)/2)
    (a : Three) (h : ∀ i j, i ≠ a → L i j = 0) : 2 ≤ T.rank := by
  let r : Fin 2 → Three := a.succAbove
  apply le_trans _ (T.rank_submatrix_le r r)
  apply small_diagonal_error (Or.inl rfl) _ (fun i j => G (r i) (r j))
    (fun _ _ => 0)
  · intro i j
    have inj : Function.Injective r := Fin.succAbove_right_injective
    simp [ht, inj.eq_iff, h (r i) (r j) (a.succAbove_ne i)]
  · simp
  · simp

lemma sparse_half (L : Triple → ℤ) (h : ∑ p, (L p)^2 ≤ 1) :
    (∀ p, (L p)^2 ≤ 1) ∧ ∃ a : Triple, ∀ p, p ≠ a → L p = 0 := by
  have he (p) : (L p)^2 ≤ 1 :=
    (Finset.single_le_sum (f := fun i => (L i)^2) (fun i _ => sq_nonneg _) (Finset.mem_univ p)).trans h
  refine ⟨he, ?_⟩
  by_cases hall : ∀ p, L p = 0
  · exact ⟨(0,0,0),fun p _ => hall p⟩
  push Not at hall
  obtain ⟨a,ha⟩ := hall
  refine ⟨a,?_⟩
  intro p hp
  by_contra hne
  have hpair := Finset.sum_le_sum_of_subset_of_nonneg (f := fun t => (L t)^2)
    (Finset.subset_univ ({p,a} : Finset Triple)) (fun t _ _ => sq_nonneg _)
  rw [Finset.sum_pair hp] at hpair
  have h₁ := sq_pos_of_ne_zero hne
  have h₂ := sq_pos_of_ne_zero ha
  omega


/-- G is the integer multiplier of 2. L is the integer numerator of L/2.
    The norm condition is written after multiplying the squared norm by 4. -/
def HalfOK (x y z : ℕ) : Prop :=
  ∃ (A : Matrix Three (Fin x × Fin z) ℂ)
    (B : Matrix (Fin y × Fin z) Three ℂ)
    (M : Three → Matrix (Fin x) (Fin y) ℂ)
    (G L : Triple → ℤ),
    (∑ p, (L p)^2) ≤ 1 ∧
    ∀ i j k, (A * (M k ⊗ₖ (1 : Matrix (Fin z) (Fin z) ℂ)) * B) i j =
      (if i=j ∧ j=k then 1 else 0) - 2*(G (i,j,k) : ℂ) - (L (i,j,k) : ℂ)/2

theorem half_lower {x y z : ℕ} (h : HalfOK x y z) : 6 ≤ (x*z)*(y*z) := by
  obtain ⟨A,B,M,G,L,hbudget,h⟩ := h
  obtain ⟨hval,⟨a,b,c⟩,hs⟩ := sparse_half L hbudget
  let Y := fun k => M k ⊗ₖ (1 : Matrix (Fin z) (Fin z) ℂ)
  let U : Matrix (Fin x × Fin z) Three ℂ := of fun i j => (Y j * B) i j
  let V : Matrix Three (Fin y × Fin z) ℂ := of fun j i => (A * Y j) j i
  let TA := A * U
  let TB := (V * B)ᵀ
  have ra : TA.rank ≤ x*z := by
    simpa using (rank_mul_le_left A U).trans A.rank_le_card_width
  have rb : TB.rank ≤ y*z := by
    unfold TB
    rw [Matrix.rank_transpose]
    simpa using (rank_mul_le_right V B).trans B.rank_le_card_height
  have ta (i j) : TA i j = (if i=j then 1 else 0) -
      2*(G (i,j,j) : ℂ) - (L (i,j,j) : ℂ)/2 := by
    have hj := h i j j
    rw [Matrix.mul_assoc] at hj
    simpa only [TA,U,Y,Matrix.mul_apply,of_apply,and_true] using hj
  have tb (i j) : TB i j = (if i=j then 1 else 0) -
      2*(G (j,i,j) : ℂ) - (L (j,i,j) : ℂ)/2 := by
    have hj := h j i j
    change (A * Y j * B) j i = _
    simpa [Y,eq_comm] using hj
  have la : 2 ≤ TA.rank := one_bad_row TA (fun i j => G (i,j,j))
    (fun i j => L (i,j,j)) ta a (fun i j hi => hs _ (by simp [hi]))
  have lb : 2 ≤ TB.rank := one_bad_row TB (fun i j => G (j,i,j))
    (fun i j => L (j,i,j)) tb b (fun i j hi => hs _ (by simp [hi]))
  by_cases hac : a=c
  · have fa : 3 ≤ TA.rank :=
      small_diagonal_error (Or.inr rfl) TA (fun i j => G (i,j,j))
        (fun i j => L (i,j,j)) ta (fun i => hval _) (by
          intro i j hij
          apply hs
          intro he
          exact hij ((congrArg Prod.fst he).trans (hac.trans (congrArg (fun p : Triple => p.2.2) he).symm)))
    exact Nat.mul_le_mul (fa.trans ra) (lb.trans rb)
  · have fb : 3 ≤ TB.rank :=
      small_diagonal_error (Or.inr rfl) TB (fun i j => G (j,i,j))
        (fun i j => L (j,i,j)) tb (fun i => hval _) (by
          intro i j _
          apply hs
          intro he
          exact hac ((congrArg Prod.fst he).symm.trans (congrArg (fun p : Triple => p.2.2) he)))
    exact Nat.mul_le_mul (la.trans ra) (fb.trans rb)

#print axioms ATGSupplement.half_lower


set_option maxHeartbeats 1000000 in
/-- The same G and L appear in all 27 equations. Indices start at zero. -/
theorem half_upper : HalfOK 2 3 1 := by
  let A : Matrix Three (Fin 2 × Fin 1) ℂ := of fun i a =>
    if a.1=0 then (if i=0 then 1 else if i=1 then -2 else 0) else if i=2 then 1 else 0
  let B : Matrix (Fin 3 × Fin 1) Three ℂ := of fun b j => if b.1=j then 1 else 0
  let M : Three → Matrix (Fin 2) (Fin 3) ℂ := fun k => of fun a b =>
    if k ≠ b then 0 else if a=0 then
      (if k=0 then 1 else if k=1 then -(1/2) else 0) else (if k=2 then 1 else 0)
  let G : Triple → ℤ := fun t => if t=(1,0,0) then 1 else 0
  let L : Triple → ℤ := fun t => if t=(0,1,1) then 1 else 0
  refine ⟨A,B,M,G,L,?_,?_⟩
  · simp [L,ite_pow]
  · intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num [A,B,M,G,L,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,Fin.sum_univ_three] <;>
      first | decide | (split_ifs <;> first | contradiction | rfl)

open Real in
theorem question_four :
    HalfOK 2 3 1 ∧ cost (1/2) (1/2) 2 3 1 = (1/2)*log 6 ∧ (1/2)*log 6 < log 3 ∧
      ∀ x y z, HalfOK x y z → (1/2)*log 6 ≤ cost (1/2) (1/2) x y z := by
  refine ⟨half_upper, ?_, ?_, ?_⟩
  · have he := log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (3:ℝ) ≠ 0)
    norm_num at he
    norm_num [cost]
    linarith
  · have hu := log_lt_log (by norm_num) (show (6:ℝ) < 3^2 by norm_num)
    rw [log_pow] at hu
    norm_num at hu
    linarith
  · intro x y z h
    have hc := half_lower h
    have hx : 0 < x := Nat.pos_of_ne_zero (by intro h; simp [h] at hc)
    have hy : 0 < y := Nat.pos_of_ne_zero (by intro h; simp [h] at hc)
    have hz : 0 < z := Nat.pos_of_ne_zero (by intro h; simp [h] at hc)
    have he : (6:ℝ) ≤ ((x:ℝ)*z)*((y:ℝ)*z) := by exact_mod_cast hc
    have hh := log_le_log (by norm_num) he
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)] at hh
    unfold cost
    linarith

#print axioms ATGSupplement.question_four
end
end ATGSupplement

