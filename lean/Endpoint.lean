import Rigidity

/-! A single saturated endpoint in the three-site exact model. -/
namespace ATGSupplement
open Matrix
noncomputable section

/-- Coefficients after contracting the A and C coordinates. The remaining B
    vector is indexed by the labels on AB and BC, in that order. -/
def fullOutput {x y z N : ℕ} (P : Fin N → Matrix (Fin z) (Fin x) ℂ)
    (Q : Fin N → Matrix (Fin x) (Fin y) ℂ) (B : Matrix (Fin N) (Fin z × Fin y) ℂ) : Prop :=
  ∀ i j, B *ᵥ (fun v => (P i * Q j) v.1 v.2) =
    if i = j then Pi.single i (1 : ℂ) else 0

theorem saturated_endpoint {x y z N : ℕ} (hN : N = z*y)
    (P : Fin N → Matrix (Fin z) (Fin x) ℂ)
    (Q : Fin N → Matrix (Fin x) (Fin y) ℂ) (B : Matrix (Fin N) (Fin z × Fin y) ℂ)
    (h : fullOutput P Q B) : N ≤ x := by
  classical
  let T : Matrix (Fin z × Fin y) (Fin N) ℂ :=
    of fun v j => (P j * Q j) v.1 v.2
  have bt : B * T = 1 := by
    ext a j
    have hcol := congrFun (h j j) a
    simpa [T, mulVec_apply, dotProduct, Matrix.mul_apply, Pi.single_apply, one_apply] using hcol
  let e := Fintype.equivOfCardEq (α := Fin N) (β := Fin z × Fin y) (by simpa using hN)
  have tb := (Matrix.mul_eq_one_comm_of_equiv e).mp bt
  have off (i j) (hij : i ≠ j) : P i * Q j = 0 := by
    have hj := congrArg (fun v => T *ᵥ v) (h i j)
    simp only [mulVec_mulVec, tb, one_mulVec, if_neg hij, mulVec_zero] at hj
    ext a b
    exact congrFun hj (a,b)
  have nonzero (i) : ∃ s b, (P i * Q i) s b ≠ 0 := by
    by_contra! hz
    have hv : (fun v : Fin z × Fin y => (P i * Q i) v.1 v.2) = 0 :=
      funext fun v => hz v.1 v.2
    have hi := congrFun (h i i) i
    simp [hv] at hi
  choose s b hn using nonzero
  let L : Matrix (Fin N) (Fin x) ℂ := of fun i a => P i (s i) a
  let R : Matrix (Fin x) (Fin N) ℂ := of fun a j => Q j a (b j)
  have lr : L * R = diagonal (fun i => (P i * Q i) (s i) (b i)) := by
    ext i j
    change (P i * Q j) (s i) (b j) = _
    by_cases he : i = j
    · subst j; simp
    · rw [off i j he, diagonal_apply_ne _ he, Matrix.zero_apply]
  have hle := (rank_mul_le_left L R).trans L.rank_le_width
  rw [lr, rank_diagonal] at hle
  simpa [hn] using hle

theorem no_322 (P : Fin 4 → Matrix (Fin 2) (Fin 3) ℂ)
    (Q : Fin 4 → Matrix (Fin 3) (Fin 2) ℂ)
    (B : Matrix (Fin 4) (Fin 2 × Fin 2) ℂ) :
    ¬fullOutput P Q B := by
  intro h
  have hf := saturated_endpoint (N := 4) (x := 3) (y := 2) (z := 2) rfl P Q B h
  omega

#print axioms ATGSupplement.no_322
end
end ATGSupplement

