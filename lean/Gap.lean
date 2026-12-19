import OffDiagonal
import Mathlib.Algebra.Ring.Fin

/-! Rank loss for a nontrivial bypass in the fixed three-site model. -/
namespace ATGSupplement
open Matrix
open scoped Kronecker
noncomputable section

variable {I X Y : Type} [Fintype I] [DecidableEq I]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

lemma rk_sub (A B : Matrix I I ℂ) :
    (A-B).rank ≤ A.rank + B.rank := by
  have hneg : (-B).rank ≤ B.rank := by
    simpa using (rank_mul_le_right (-1 : Matrix I I ℂ) B)
  rw [sub_eq_add_neg]
  exact (rk_add ..).trans (Nat.add_le_add_left hneg _)

lemma small_pair {P Q : Matrix I I ℂ} {b : ℕ}
    (hP : smallComm P b) (hQ : smallComm Q b) :
    (P*Q-Q*P).rank ≤ 7*b := by
  obtain ⟨d,hd⟩ := diagonal_approx hQ
  let E := Q - diagonal d
  have he : (P * E - E * P).rank ≤ 3*b + 3*b :=
    (rk_sub ..).trans (Nat.add_le_add ((rank_mul_le_right ..).trans hd)
        ((rank_mul_le_left ..).trans hd))
  have split : P*Q-Q*P = (P * diagonal d - diagonal d * P) + (P * E - E * P) := by
    dsimp [E]
    rw [Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [split]
  exact (rk_add ..).trans ((Nat.add_le_add (hP d) he).trans (by omega))

/-- A cyclic shift with nonzero weights is a commutator. -/
lemma commutator_pair {z : ℕ} (hz : 2 ≤ z) :
    ∃ H J L : Matrix (Fin z) (Fin z) ℂ, L * (H*J-J*H) = 1 := by
  letI : NeZero z := ⟨by omega⟩
  let e := Equiv.addRight (1 : Fin z)
  have derange (i : Fin z) : e i ≠ i := by
    change i + 1 ≠ i
    intro hi
    have hn : (1 : Fin z) = 0 := add_left_cancel (hi.trans (add_zero i).symm)
    have hv := congrArg Fin.val hn
    simp [Nat.mod_eq_of_lt (show 1 < z by omega)] at hv
  let t := fun i : Fin z => (i.val : ℂ)
  have ht (i) : t i - t (e i) ≠ 0 := by
    simp only [sub_ne_zero, t, ne_eq, Nat.cast_inj]
    exact fun h => derange i (Fin.ext h.symm)
  let H := diagonal t
  let J : Matrix (Fin z) (Fin z) ℂ := of fun i j => if i = e.symm j then 1 else 0
  let L : Matrix (Fin z) (Fin z) ℂ :=
    of fun i j => if j = e.symm i then (t j - t i)⁻¹ else 0
  refine ⟨H,J,L,?_⟩
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm i)]
  · simp only [L, H, J, of_apply, if_true, Matrix.sub_apply,
      Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.one_apply]
    by_cases h : i = j
    · subst j
      have hne := ht (e.symm i)
      rw [Equiv.apply_symm_apply] at hne
      simp [hne]
    · simp [h]
  · intro k _ hk
    simp [L,hk]
  · simp

omit [DecidableEq X] in
lemma card_le_split (A : Matrix I X ℂ) (U : Matrix X I ℂ) (h : A*U = 1) :
    Fintype.card I ≤ Fintype.card X := by
  have hr := (rank_mul_le_left A U).trans A.rank_le_card_width
  rwa [h, rank_one] at hr

lemma complement_rank (A : Matrix I X ℂ) (U : Matrix X I ℂ) (h : A*U = 1) :
    (1-U*A).rank ≤ Fintype.card X - Fintype.card I := by
  have hr := rank_mul_le_left A U
  rw [h, rank_one] at hr
  have hzero : A * (1-U*A) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h, Matrix.one_mul, sub_self]
  have hs := rank_add_rank_le_card_of_mul_eq_zero hzero
  omega

omit [Fintype I] [DecidableEq I] [DecidableEq X] [DecidableEq Y] in
lemma sandwich (A : Matrix I X ℂ) (E : Matrix X X ℂ) (B : Matrix X Y ℂ) :
    (A * E * B).rank ≤ E.rank :=
  (rank_mul_le_left ..).trans (rank_mul_le_right ..)


/-- A compressed operator almost commutes with every exact output slice. -/
lemma intertwine_diagonals
    (A : Matrix I X ℂ) (B : Matrix Y I ℂ) (F : (I → ℂ) → Matrix X Y ℂ)
    (h : ∀ t, A * F t * B = diagonal t)
    (T : Matrix X X ℂ) (S : Matrix Y Y ℂ) (hs : ∀ t, T * F t = F t * S) :
    smallComm (A * T * (F (fun _ => 1) * B))
      ((Fintype.card X - Fintype.card I)+(Fintype.card Y - Fintype.card I)) := by
  let U := F (fun _ => 1) * B
  let V := A * F (fun _ => 1)
  have au : A * U = 1 := by
    exact
      (Matrix.mul_assoc ..).symm.trans ((h _).trans diagonal_one)
  have vb : V * B = 1 := (h _).trans diagonal_one
  have he : A * T * U = V * S * B := by
    dsimp only [U,V]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc T, hs]
  intro t
  have tri : A * T * (F t * B) = A * F t * (S * B) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc T, hs, Matrix.mul_assoc, Matrix.mul_assoc]
  have eq : A*T*U * diagonal t - diagonal t * (A*T*U) =
      A * F t * (1 - B*V) * (S*B) -
      A * T * (1 - U*A) * (F t * B) := by
    rw [← h, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.mul_one, Matrix.mul_one, Matrix.sub_mul, Matrix.sub_mul, tri]
    have hx : A * F t * (B * V) * (S * B) =
        A * F t * B * (A * T * U) := by rw [he]; simp only [Matrix.mul_assoc]
    rw [hx]
    simp only [Matrix.mul_assoc]
    abel
  change (A*T*U * diagonal t - diagonal t * (A*T*U)).rank ≤ _
  rw [eq, Nat.add_comm]
  exact (rk_sub ..).trans (Nat.add_le_add
    ((sandwich ..).trans (complement_rank V B vb))
    ((sandwich ..).trans (complement_rank A U au)))

/-- The product defect factors through the omitted subspace. -/
lemma compression_defect (A : Matrix I X ℂ) (U : Matrix X I ℂ)
    (au : A * U = 1) (T S : Matrix X X ℂ) :
    (A * (T*S) * U - (A*T*U)*(A*S*U)).rank ≤ Fintype.card X - Fintype.card I := by
  have e : A * (T*S) * U - (A*T*U)*(A*S*U) = A*T*(1-U*A)*(S*U) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
  rw [e]
  exact (sandwich ..).trans (complement_rank A U au)

/-- The compression of a left-invertible matrix loses at most the codimension. -/
lemma compression_lower (A : Matrix I X ℂ) (U : Matrix X I ℂ)
    (au : A * U = 1) (T L : Matrix X X ℂ) (hl : L*T = 1) :
    Fintype.card I ≤ (A*T*U).rank + (Fintype.card X - Fintype.card I) := by
  have hdef := compression_defect A U au L T
  rw [hl, Matrix.mul_one, au] at hdef
  let Z := (A*L*U)*(A*T*U)
  have hz : Z.rank ≤ (A*T*U).rank := rank_mul_le_right ..
  have hh := rk_add Z (1 - Z)
  rw [add_sub_cancel, rank_one] at hh
  exact hh.trans (Nat.add_le_add hz hdef)

theorem compressed_commutator_bound
    (A : Matrix I X ℂ) (U : Matrix X I ℂ) (au : A*U=1)
    (T S L : Matrix X X ℂ) (hl : L * (T*S-S*T) = 1)
    (b : ℕ) (hb : Fintype.card X - Fintype.card I ≤ b)
    (ht : smallComm (A*T*U) b) (hs : smallComm (A*S*U) b) :
    Fintype.card I ≤ 10*b := by
  have low := compression_lower A U au _ L hl
  have hcomm := small_pair ht hs
  have hts := compression_defect A U au T S
  have hst := compression_defect A U au S T
  let D := A*(T*S)*U - (A*T*U)*(A*S*U)
  let E := A*(S*T)*U - (A*S*U)*(A*T*U)
  let C := (A*T*U)*(A*S*U) - (A*S*U)*(A*T*U)
  have eq : A * (T*S-S*T) * U = C + (D-E) := by
    dsimp only [C,D,E]
    rw [Matrix.mul_sub, Matrix.sub_mul]
    abel
  have high : (A * (T*S-S*T) * U).rank ≤ 7*b +
      ((Fintype.card X - Fintype.card I) + (Fintype.card X - Fintype.card I)) := by
    rw [eq]
    exact (rk_add ..).trans (Nat.add_le_add hcomm
      ((rk_sub ..).trans (Nat.add_le_add hts hst)))
  omega


/-- For a triangle with a nontrivial AB label the two endpoint dimensions
    cannot both be arbitrarily close to their target dimensions.
    The hypothesis states the restriction identity for every middle covector. -/
theorem triangle_gap {x y z N : ℕ} (hz : 2 ≤ z)
    (A : Matrix (Fin N) (Fin x × Fin z) ℂ)
    (B : Matrix (Fin y × Fin z) (Fin N) ℂ)
    (M : (Fin N → ℂ) → Matrix (Fin x) (Fin y) ℂ)
    (h : ∀ t, A * (M t ⊗ₖ (1 : Matrix (Fin z) (Fin z) ℂ)) * B = diagonal t) :
    N ≤ x*z ∧ N ≤ y*z ∧ N ≤ 10*((x*z - N) + (y*z - N)) := by
  let F := fun t => M t ⊗ₖ (1 : Matrix (Fin z) (Fin z) ℂ)
  let U := F (fun _ => 1) * B
  let V := A * F (fun _ => 1)
  let T := fun H : Matrix (Fin z) (Fin z) ℂ => (1 : Matrix (Fin x) (Fin x) ℂ) ⊗ₖ H
  let S := fun H : Matrix (Fin z) (Fin z) ℂ => (1 : Matrix (Fin y) (Fin y) ℂ) ⊗ₖ H
  have hau : A * U = 1 := (Matrix.mul_assoc ..).symm.trans ((h _).trans diagonal_one)
  have hvb : V * B = 1 := (h _).trans diagonal_one
  have sm (H : Matrix (Fin z) (Fin z) ℂ) :
      smallComm (A * T H * U) ((x*z-N)+(y*z-N)) := by
    have intertwine (t) : T H * F t = F t * S H := by
      dsimp only [F,T,S]
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
    simpa only [Fintype.card_prod, Fintype.card_fin] using
      (intertwine_diagonals A B F h (T H) (S H) intertwine)
  obtain ⟨H,J,L,hl⟩ := commutator_pair hz
  have mult (P Q : Matrix (Fin z) (Fin z) ℂ) : T P * T Q = T (P*Q) := by
    dsimp only [T]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have sub (P Q : Matrix (Fin z) (Fin z) ℂ) : T P - T Q = T (P-Q) := by
    ext ⟨i,j⟩ ⟨a,b⟩
    simp [T, mul_sub]
  have hinv : T L * (T H * T J - T J * T H) = 1 := by
    rw [mult,mult,sub,mult,hl]
    exact one_kronecker_one
  have hb : Fintype.card (Fin x × Fin z) - Fintype.card (Fin N) ≤
      (x*z-N)+(y*z-N) := by simp
  refine ⟨by simpa using card_le_split A U hau, by simpa using card_le_split V B hvb, ?_⟩
  simpa only [Fintype.card_fin] using
    compressed_commutator_bound A U hau (T H) (T J) (T L) hinv _ hb (sm H) (sm J)

#print axioms ATGSupplement.triangle_gap
end
end ATGSupplement

