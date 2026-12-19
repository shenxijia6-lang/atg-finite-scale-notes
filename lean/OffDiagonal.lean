import Rigidity
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Diagonal approximation for the finite slice spaces. -/
namespace ATGSupplement
open Matrix
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def smallComm (R : Matrix ι ι ℂ) (b : ℕ) : Prop :=
  ∀ d : ι → ℂ, (R * diagonal d - diagonal d * R).rank ≤ b

/-- Permit arbitrary finite index types so that adjoining one index uses a sum. -/
def hasMinor (R : Matrix ι ι ℂ) (k : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (r c : J → ι),
    Fintype.card J = k ∧ (∀ a b, r a ≠ c b) ∧ IsUnit (R.submatrix r c)

theorem minor_bound {R : Matrix ι ι ℂ} {b k : ℕ} (h : smallComm R b)
    (hm : hasMinor R k) : k ≤ b := by
  classical
  obtain ⟨J,inst,dec,r,c,rfl,disj,hu⟩ := hm
  let d : ι → ℂ := fun a => if a ∈ Set.range c then 1 else 0
  have e : (R * diagonal d - diagonal d * R).submatrix r c = R.submatrix r c := by
    ext i j
    have hr : r i ∉ Set.range c := by
      rintro ⟨a,he⟩
      exact disj i a he.symm
    simp only [submatrix_apply, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, d,
      if_neg hr, if_pos (Set.mem_range_self j), mul_one, zero_mul, sub_zero]
  have hk := ((R * diagonal d - diagonal d * R).rank_submatrix_le r c).trans (h d)
  rw [e, ← hu.unit_spec, Matrix.rank_unit] at hk
  exact hk

theorem maximal_minor {R : Matrix ι ι ℂ} {b : ℕ} (h : smallComm R b) :
    ∃ k, k ≤ b ∧ hasMinor R k ∧ ¬ hasMinor R (k+1) := by
  classical
  have h0 : hasMinor R 0 := by
    refine ⟨Empty, inferInstance, inferInstance, Empty.elim, Empty.elim,
      by simp, (by intro a; exact a.elim), ?_⟩
    rw [isUnit_iff_isUnit_det, Matrix.det_isEmpty]
    exact isUnit_one
  let k := Nat.findGreatest (hasMinor R) b
  have hk : hasMinor R k := Nat.findGreatest_spec (Nat.zero_le b) h0
  refine ⟨k, minor_bound h hk, hk, ?_⟩
  intro hh
  have := Nat.le_findGreatest (minor_bound h hh) hh
  exact Nat.not_succ_le_self k this

variable {J : Type} [Fintype J] [DecidableEq J]

omit [Fintype ι] [DecidableEq ι] in
/-- An off-diagonal entry with disjoint new indices extends the minor if its Schur
    complement is nonzero. -/
theorem outside_zero (R : Matrix ι ι ℂ) (r c : J → ι)
    (disj : ∀ a b, r a ≠ c b) (hu : IsUnit (R.submatrix r c))
    (maximal : ¬ hasMinor R (Fintype.card J + 1))
    (i j : ι) (hi : i ∉ Set.range c) (hj : j ∉ Set.range r) (hne : i ≠ j) :
    (R - R.submatrix id c * (R.submatrix r c)⁻¹ * R.submatrix r id) i j = 0 := by
  classical
  by_contra hh
  apply maximal
  let r' : J ⊕ Unit → ι := Sum.elim r (fun _ => i)
  let c' : J ⊕ Unit → ι := Sum.elim c (fun _ => j)
  refine ⟨J ⊕ Unit, inferInstance, inferInstance, r', c', by simp, ?_, ?_⟩
  · rintro (a|a) (b|b)
    · exact disj a b
    · exact fun e => hj ⟨a,e⟩
    · exact fun e => hi ⟨b,Eq.symm e⟩
    · exact hne
  · let C := R.submatrix (fun _ : Unit => i) c
    let B := R.submatrix r (fun _ : Unit => j)
    let D := R.submatrix (fun _ : Unit => i) (fun _ : Unit => j)
    letI := hu.invertible
    have eq : R.submatrix r' c' = fromBlocks (R.submatrix r c) B C D := by
      ext (a|a) (b|b) <;> rfl
    rw [eq, isUnit_fromBlocks_iff_of_invertible₁₁, invOf_eq_nonsing_inv,
      isUnit_iff_isUnit_det, det_unique, isUnit_iff_ne_zero]
    exact hh


omit [DecidableEq J] in
lemma range_mask_bound (r : J → ι) [DecidablePred (· ∈ Set.range r)] :
    (diagonal (fun a => if a ∈ Set.range r then (1 : ℂ) else 0)).rank ≤ Fintype.card J := by
  classical
  rw [Matrix.rank_diagonal]
  suffices h : {i | (if i ∈ Set.range r then (1 : ℂ) else 0) ≠ 0} = Set.range r by
    exact le_trans (Fintype.card_congr (Equiv.setCongr h)).le (Fintype.card_range_le r)
  ext a; simp

/-- Uniform commutator bounds against all diagonals force a rank-3b
    approximation by a diagonal matrix. -/
theorem diagonal_approx {R : Matrix ι ι ℂ} {b : ℕ} (h : smallComm R b) :
    ∃ d : ι → ℂ, (R - diagonal d).rank ≤ 3*b := by
  classical
  obtain ⟨k,hk,⟨J,inst,dec,r,c,rfl,disj,hu⟩,maximal⟩ := maximal_minor h
  let B := R.submatrix id c * (R.submatrix r c)⁻¹ * R.submatrix r id
  have hb : B.rank ≤ Fintype.card J := (rank_mul_le_left ..).trans (rank_le_card_width _)
  let E := R - B
  let d := fun i => E i i
  let W := E - diagonal d
  let P := diagonal (fun a => if a ∈ Set.range c then (1 : ℂ) else 0)
  let Q := diagonal (fun a => if a ∈ Set.range r then (1 : ℂ) else 0)
  have he : W = P * W + (W - P * W) * Q := by
    ext a b
    have hp : (P * W) a b = (if a ∈ Set.range c then 1 else 0 : ℂ) * W a b :=
      diagonal_mul .. 
    have hq : ((W - P * W) * Q) a b =
        (W - P * W) a b * (if b ∈ Set.range r then 1 else 0 : ℂ) :=
      mul_diagonal ..
    rw [Matrix.add_apply, hq, Matrix.sub_apply, hp]
    by_cases ha : a ∈ Set.range c
    · simp [ha]
    by_cases hb : b ∈ Set.range r
    · simp [ha,hb]
    have hw : W a b = 0 := by
      by_cases h : a = b
      · subst b; simp [W, d]
      · dsimp only [W]
        rw [Matrix.sub_apply, diagonal_apply_ne _ h, sub_zero]
        exact outside_zero R r c disj hu maximal a b ha hb h
    simp [hw]
  have hp : (P * W).rank ≤ Fintype.card J :=
    (rank_mul_le_left ..).trans (range_mask_bound c)
  have hq : ((W - P * W) * Q).rank ≤ Fintype.card J :=
    (rank_mul_le_right ..).trans (range_mask_bound r)
  have hw : W.rank ≤ Fintype.card J + Fintype.card J := by
    rw [he]
    exact (rk_add ..).trans (Nat.add_le_add hp hq)
  refine ⟨d, ?_⟩
  have hdecomp : R - diagonal d = B + W := by
    dsimp only [W, E]
    abel
  rw [hdecomp]
  exact (rk_add ..).trans ((Nat.add_le_add hb hw).trans (by omega))

#print axioms ATGSupplement.diagonal_approx
end
end ATGSupplement
