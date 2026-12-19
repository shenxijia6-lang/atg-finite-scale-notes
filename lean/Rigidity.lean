import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Exact equality for the sum of three-site wire restrictions. -/
namespace ATGSupplement
open Matrix
open scoped Kronecker
noncomputable section

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

omit [Fintype ι] in
lemma rk_add (A B : Matrix ι κ ℂ) :
    (A + B).rank ≤ A.rank + B.rank := by
  rw [rank, rank, rank, Matrix.mulVecLin_add]
  have h := LinearMap.rank_add_le A.mulVecLin B.mulVecLin
  have ha := Module.rank_lt_aleph0 ℂ (LinearMap.range A.mulVecLin)
  have hb := Module.rank_lt_aleph0 ℂ (LinearMap.range B.mulVecLin)
  have h' := Cardinal.toNat_le_toNat h (Cardinal.add_lt_aleph0 ha hb)
  rw [Cardinal.toNat_add ha hb] at h'
  exact h'

omit [Fintype ι] in
lemma rk_sum (M : τ → Matrix ι κ ℂ) :
    (∑ i, M i).rank ≤ ∑ i, (M i).rank := by
  classical
  induction (Finset.univ : Finset τ) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (rk_add ..).trans (Nat.add_le_add_left ih _)

variable [DecidableEq ι] [DecidableEq τ]

/-- Concatenate the paired endpoint maps. A square left inverse gives the
    biorthogonality identities, including the rectangular off-diagonal ones. -/
theorem block_inverse {J : τ → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (U : ∀ i, Matrix ι (J i) ℂ) (V : ∀ i, Matrix (J i) ι ℂ)
    (hc : Fintype.card ι = ∑ i, Fintype.card (J i))
    (h : ∑ i, U i * V i = 1) :
    (∀ i, V i * U i = 1) ∧ (∀ i j, i ≠ j → V i * U j = 0) := by
  let A : Matrix ι (Sigma J) ℂ := of fun a k => U k.1 a k.2
  let B : Matrix (Sigma J) ι ℂ := of fun k b => V k.1 k.2 b
  have ab : A * B = 1 := by
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_sigma, ← h, Matrix.sum_apply]
    rfl
  let e := Fintype.equivOfCardEq (α := ι) (β := Sigma J) (by rwa [Fintype.card_sigma])
  have ba := (Matrix.mul_eq_one_comm_of_equiv e).mp ab
  constructor
  · intro i
    ext a b
    have hh := congrArg (fun M => M (Sigma.mk i a) (Sigma.mk i b)) ba
    simpa [A, B, Matrix.mul_apply, Matrix.one_apply] using hh
  · intro i j hij
    ext a b
    have hh := congrArg (fun M => M (Sigma.mk i a) (Sigma.mk j b)) ba
    simpa [A, B, Matrix.mul_apply, Matrix.one_apply, hij] using hh

/-- A cost bound at the midpoint is just an integer product bound. -/
lemma saturate_pair {u v k : ℕ} (hk : 0 < k)
    (h : u * v ≤ k * k) (hu : k ≤ u) (hv : k ≤ v) : u = k ∧ v = k := by
  constructor
  · by_contra! H
    have h1 : k * k < u * k := Nat.mul_lt_mul_of_pos_right (by omega) hk
    have h2 := Nat.mul_le_mul_left u hv
    omega
  · by_contra! H
    have h1 : k * k < k * v := Nat.mul_lt_mul_of_pos_left (by omega) hk
    have h2 := Nat.mul_le_mul_right v hu
    omega

/-- The arithmetic step from the capacity inequality of the frozen note.
    The only trials required are j = 0, min(x,z) and 1. -/
theorem capacity_saturation {m K : ℕ} (hK : 0 < K)
    (x y z g : Fin m → ℕ)
    (hx : ∀ i, 0 < x i) (hz : ∀ i, 0 < z i)
    (hc : ∀ i, (x i*z i)*(y i*z i) ≤ K*K)
    (hcap : m*K ≤ ∑ i, g i)
    (htrial : ∀ i j, j ≤ x i → j ≤ z i →
      g i ≤ (x i-j)*(z i-j)+j*y i) :
    ∀ i, g i = K ∧ x i = K ∧ y i = K ∧ z i = 1 := by
  have cuts (i) : g i ≤ x i*z i ∧ g i ≤ y i*z i := by
    constructor
    · simpa using htrial i 0 (by omega) (by omega)
    · rcases le_total (z i) (x i) with h|h
      · simpa [mul_comm] using htrial i (z i) h le_rfl
      · have h' : g i ≤ x i * y i := by simpa using htrial i (x i) le_rfl h
        rw [mul_comm]
        exact h'.trans (Nat.mul_le_mul_right _ h)
  have bound (i) (_ : i ∈ Finset.univ) : g i ≤ K := by
    have he := (Nat.mul_le_mul (cuts i).1 (cuts i).2).trans (hc i)
    nlinarith
  have he : (∑ i, g i) = ∑ _ : Fin m, K :=
    le_antisymm (Finset.sum_le_sum bound) (by simpa using hcap)
  intro i
  have hg := (Finset.sum_eq_sum_iff_of_le bound).mp he i (Finset.mem_univ _)
  have ⟨hu,hv⟩ := saturate_pair hK (hc i) (hg ▸ (cuts i).1) (hg ▸ (cuts i).2)
  have hxy : x i = y i := Nat.eq_of_mul_eq_mul_right (hz i) (hu.trans hv.symm)
  have hh := htrial i 1 (hx i) (hz i)
  have h1 : (x i - 1 + 1) * (z i - 1 + 1) = K := by
    rw [Nat.sub_add_cancel (hx i), Nat.sub_add_cancel (hz i), hu]
  have hzi : z i = 1 := by
    rw [← hxy] at hh
    have := hx i
    have := hz i
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at h1
    omega
  simp_all


/-- The coordinate support is extracted from orthogonal idempotents in the
    algebraic sense. No Hermitian structure is used. -/
lemma coordinate_blocks (P : τ → Matrix ι ι ℂ) (K : ℕ)
    (hs : ∑ i, P i = 1)
    (hp : ∀ i, P i * P i = P i)
    (hz : ∀ i j, i ≠ j → P i * P j = 0)
    (hr : ∀ i, (P i).rank = K)
    (hd : ∀ i (t : ι → ℂ), P i * diagonal t = diagonal t * P i) :
    ∃ s : τ → Finset ι, (∀ i, (s i).card = K) ∧
      (∀ a, ∃! i, a ∈ s i) ∧
      ∀ i, P i = diagonal (fun a => if a ∈ s i then 1 else 0) := by
  classical
  have off (i) (a b : ι) (hab : a ≠ b) : P i a b = 0 := by
    have h := congrArg (fun M => M a b) (hd i (fun j => if j = b then 1 else 0))
    simpa [Matrix.mul_diagonal, Matrix.diagonal_mul, hab] using h
  let s : τ → Finset ι := fun i => Finset.univ.filter (fun a => P i a a ≠ 0)
  have mem (i a) : a ∈ s i ↔ P i a a ≠ 0 := by simp [s]
  have val (i a) : P i a a = if a ∈ s i then 1 else 0 := by
    have hi := congrArg (fun M => M a a) (hp i)
    change (P i * P i) a a = P i a a at hi
    rw [Matrix.mul_apply, Finset.sum_eq_single a] at hi
    · split
      · rename_i H
        exact mul_left_cancel₀ ((mem i a).mp H) (hi.trans (mul_one _).symm)
      · rename_i H
        exact not_not.mp (mt (mem i a).mpr H)
    · intro b _ hba
      rw [off i b a hba, mul_zero]
    · simp
  have form (i) : P i = diagonal (fun a => if a ∈ s i then 1 else 0) := by
    ext a b
    by_cases e : a = b
    · subst b
      rw [diagonal_apply_eq, val]
    · simp [e, off i a b e]
  refine ⟨s, ?_, ?_, form⟩
  · intro i
    have h := hr i
    rw [form, Matrix.rank_diagonal] at h
    simpa using h
  · intro a
    have hex : ∃ i, a ∈ s i := by
      by_contra! he
      have h := congrArg (fun M => M a a) hs
      simp [Matrix.sum_apply, fun i => (val i a).trans (if_neg (he i))] at h
    obtain ⟨i,hi⟩ := hex
    refine ⟨i, hi, ?_⟩
    intro j hj
    by_contra hne
    have h := congrArg (fun M => M a a) (hz j i hne)
    rw [form j, form i] at h
    simp [hi, hj] at h

/-- An independent matrix proof. The all-ones member first forces all local
    dimensions and all ranks to saturate. No capacity bound is assumed. -/
theorem exact_blocks {X Y : τ → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (Y i)]
    (K : ℕ) (hK : 0 < K) (hN : Fintype.card ι = Fintype.card τ * K)
    (A : ∀ i, Matrix ι (X i) ℂ) (B : ∀ i, Matrix (Y i) ι ℂ)
    (W : ∀ i, (ι → ℂ) → Matrix (X i) (Y i) ℂ)
    (hcost : ∀ i, Fintype.card (X i) * Fintype.card (Y i) ≤ K*K)
    (h : ∀ t, ∑ i, A i * W i t * B i = diagonal t) :
    (∀ i, Fintype.card (X i) = K ∧ Fintype.card (Y i) = K) ∧
    ∃ s : τ → Finset ι, (∀ i, (s i).card = K) ∧
      (∀ a, ∃! i, a ∈ s i) ∧
      ∀ i (t : ι → ℂ), A i * W i t * B i =
        diagonal (fun a => if a ∈ s i then t a else 0) := by
  classical
  let P := fun i => A i * W i (fun _ => 1) * B i
  have hP : ∑ i, P i = 1 := (h _).trans Matrix.diagonal_one
  have ranks (i) : (P i).rank ≤ Fintype.card (X i) ∧ (P i).rank ≤ Fintype.card (Y i) :=
    ⟨(rank_mul_le_left ..).trans ((rank_mul_le_left ..).trans (rank_le_card_width _)),
     (rank_mul_le_right ..).trans (rank_le_card_height _)⟩
  have bound (i) (_ : i ∈ Finset.univ) : (P i).rank ≤ K := by
    have hsq := (Nat.mul_le_mul (ranks i).1 (ranks i).2).trans (hcost i)
    nlinarith
  have eqs : (∑ i, (P i).rank) = ∑ _ : τ, K := by
    have hsum := rk_sum P
    rw [hP, rank_one, hN] at hsum
    exact le_antisymm (Finset.sum_le_sum bound) (by simpa using hsum)
  have eqP (i) : (P i).rank = K :=
    (Finset.sum_eq_sum_iff_of_le bound).mp eqs i (Finset.mem_univ _)
  have dims (i) : Fintype.card (X i) = K ∧ Fintype.card (Y i) = K :=
    saturate_pair hK (hcost i) ((eqP i) ▸ (ranks i).1) ((eqP i) ▸ (ranks i).2)
  let R := fun i => W i (fun _ => 1) * B i
  let L := fun i => A i * W i (fun _ => 1)
  have hX : Fintype.card ι = ∑ i, Fintype.card (X i) := by
    simp [fun i => (dims i).1, hN]
  have hY : Fintype.card ι = ∑ i, Fintype.card (Y i) := by
    simp [fun i => (dims i).2, hN]
  have hAR : ∑ i, A i * R i = 1 := by
    simpa only [P, R, Matrix.mul_assoc] using hP
  obtain ⟨hra,hra'⟩ := block_inverse A R hX hAR
  obtain ⟨hbl,hbl'⟩ := block_inverse L B hY hP
  have hpa (i) : P i = A i * R i := Matrix.mul_assoc ..
  have hpb (i) : P i = L i * B i := rfl
  have fixA (i) : P i * A i = A i := by
    rw [hpa, Matrix.mul_assoc, hra, Matrix.mul_one]
  have killA (i j) (hne : i ≠ j) : P i * A j = 0 := by
    rw [hpa, Matrix.mul_assoc, hra' _ _ hne, Matrix.mul_zero]
  have left (i t) : P i * diagonal t = A i * W i t * B i := by
    rw [← h t, Matrix.mul_sum, Finset.sum_eq_single i]
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, fixA]
    · intro j _ hji
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, killA i j hji.symm,
        Matrix.zero_mul, Matrix.zero_mul]
    · simp
  have right (i t) : diagonal t * P i = A i * W i t * B i := by
    rw [← h t, Matrix.sum_mul, Finset.sum_eq_single i]
    · rw [Matrix.mul_assoc, hpb, ← Matrix.mul_assoc (B i), hbl, Matrix.one_mul]
    · intro j _ hji
      rw [Matrix.mul_assoc, hpb, ← Matrix.mul_assoc (B j), hbl' _ _ hji,
        Matrix.zero_mul, Matrix.mul_zero]
    · simp
  have idem (i) : P i * P i = P i := by
    calc
      P i * P i = P i * (A i * R i) := by rw [← hpa]
      _ = P i := by rw [← Matrix.mul_assoc, fixA, ← hpa]
  have orth (i j) (hne : i ≠ j) : P i * P j = 0 := by
    rw [hpa j, ← Matrix.mul_assoc, killA i j hne, Matrix.zero_mul]
  obtain ⟨s,hs,hu,hform⟩ := coordinate_blocks P K hP idem orth eqP
    (fun i t => (left i t).trans (right i t).symm)
  refine ⟨dims, s, hs, hu, ?_⟩
  intro i t
  rw [← left, hform]
  ext a b
  by_cases e : a = b
  · subst b
    by_cases hm : a ∈ s i <;> simp [hm]
  · simp [e]


/-- Every nonzero middle slice of the unrestricted wire tensor has rank at least z. -/
lemma kron_rk {x y z : ℕ} (M : Matrix (Fin x) (Fin y) ℂ)
    (hne : M ≠ 0) :
    z ≤ (M ⊗ₖ (1 : Matrix (Fin z) (Fin z) ℂ)).rank := by
  classical
  have h : ∃ i j, M i j ≠ 0 := by
    by_contra! H
    exact hne (by ext i j; exact H i j)
  obtain ⟨i,j,hn⟩ := h
  let T := M ⊗ₖ (1 : Matrix (Fin z) (Fin z) ℂ)
  have ht : T.submatrix (fun s => (i,s)) (fun s => (j,s)) =
      diagonal (fun _ : Fin z => M i j) := by
    ext a b
    by_cases e : a = b <;> simp [T, one_apply, e]
  have hh := T.rank_submatrix_le (fun s => (i,s)) (fun s => (j,s))
  rw [ht, rank_diagonal] at hh
  simpa [hn] using hh

/-- Midpoint rigidity in coordinates from the defining identity for all slices.
    In particular the proof has no dependency on a geometric capacity oracle. -/
theorem midpoint_rigidity {m K N : ℕ} (hK : 0 < K) (hN : N = m*K)
    (x y z : Fin m → ℕ) (hz : ∀ i, 0 < z i)
    (A : ∀ i, Matrix (Fin N) (Fin (x i) × Fin (z i)) ℂ)
    (B : ∀ i, Matrix (Fin (y i) × Fin (z i)) (Fin N) ℂ)
    (M : ∀ i, (Fin N → ℂ) → Matrix (Fin (x i)) (Fin (y i)) ℂ)
    (hcost : ∀ i, (x i*z i)*(y i*z i) ≤ K*K)
    (h : ∀ t, ∑ i, A i * (M i t ⊗ₖ (1 : Matrix (Fin (z i)) (Fin (z i)) ℂ)) * B i =
      diagonal t) :
    (∀ i, x i = K ∧ y i = K ∧ z i = 1) ∧
    ∃ s : Fin m → Finset (Fin N), (∀ i, (s i).card = K) ∧
      (∀ a, ∃! i, a ∈ s i) ∧
      ∀ i (t : Fin N → ℂ), A i * (M i t ⊗ₖ (1 : Matrix (Fin (z i)) (Fin (z i)) ℂ)) * B i =
        diagonal (fun a => if a ∈ s i then t a else 0) := by
  classical
  let W := fun i t => M i t ⊗ₖ (1 : Matrix (Fin (z i)) (Fin (z i)) ℂ)
  obtain ⟨dims,ex⟩ := exact_blocks K hK (by simpa using hN) A B W
    (by simpa using hcost) h
  refine ⟨?_, ex⟩
  obtain ⟨s,hs,_,hform⟩ := ex
  let R := fun i => W i (fun _ => 1) * B i
  let L := fun i => A i * W i (fun _ => 1)
  have har : ∑ i, A i * R i = 1 := by
    simpa only [R, W, Matrix.mul_assoc, diagonal_one] using h (fun _ => 1)
  have hlb : ∑ i, L i * B i = 1 := (h _).trans diagonal_one
  have hra := (block_inverse A R (by simp only [fun i => (dims i).1]; simp [hN]) har).1
  have hbl := (block_inverse L B (by simp only [fun i => (dims i).2]; simp [hN]) hlb).1
  intro i
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (s i).card by rw [hs]; exact hK)
  let t : Fin N → ℂ := fun a => if a = j then 1 else 0
  have e : A i * W i t * B i = diagonal t := by
    rw [hform]
    congr 1
    funext a
    by_cases h : a = j
    · simp [h,hj]
    · simp [t,h]
  have ne : M i t ≠ 0 := by
    intro hzero
    have hh := congrArg (fun G => G j j) e
    simp [W, hzero, t] at hh
  have eq : W i t = R i * diagonal t * L i := by
    rw [← e, ← Matrix.mul_assoc (R i), ← Matrix.mul_assoc (R i), hra,
      Matrix.one_mul, Matrix.mul_assoc, hbl, Matrix.mul_one]
  have hr : (diagonal t).rank = 1 := by
    rw [rank_diagonal]
    simp [t]
  have hu : z i ≤ 1 := calc
    z i ≤ (W i t).rank := kron_rk _ ne
    _ = (R i * diagonal t * L i).rank := congrArg Matrix.rank eq
    _ ≤ (diagonal t).rank := (rank_mul_le_left ..).trans (rank_mul_le_right ..)
    _ = 1 := hr
  have h1 : z i = 1 := le_antisymm hu (hz i)
  simpa [h1] using dims i

#print axioms ATGSupplement.capacity_saturation
#print axioms ATGSupplement.midpoint_rigidity

end
end ATGSupplement

