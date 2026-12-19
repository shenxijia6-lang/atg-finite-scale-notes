import Cost

/-! Convert the actual weighted line budget into the saturation hypotheses.
    No modular result or geometric rank bound is used. -/
namespace ATGSupplement
open Matrix Real
open scoped Kronecker
noncomputable section

lemma weighted_saturation {x y z K : ℕ} {a : ℝ}
    (hk : 0 < K) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ha : 0<a) (ha' : a<1)
    (hc : cost a (1-a) x y z ≤ log (K:ℝ))
    (hp : K ≤ x*z) (hq : K ≤ y*z) :
    x*z=K ∧ y*z=K := by
  have e : a*log ((x:ℝ)*z)+(1-a)*log ((y:ℝ)*z) ≤ log (K:ℝ) := by
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
    unfold cost at hc
    linarith
  have hu := Real.log_le_log (by positivity) (show (K:ℝ) ≤ (x:ℝ)*z by exact_mod_cast hp)
  have hv := Real.log_le_log (by positivity) (show (K:ℝ) ≤ (y:ℝ)*z by exact_mod_cast hq)
  constructor
  · by_contra! hne
    have h := Real.log_lt_log (by positivity)
      (show (K:ℝ) < (x:ℝ)*z by exact_mod_cast (show K < x*z by omega))
    linarith [mul_lt_mul_of_pos_left h ha, mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr ha'.le)]
  · by_contra! hne
    have h := Real.log_lt_log (by positivity)
      (show (K:ℝ) < (y:ℝ)*z by exact_mod_cast (show K < y*z by omega))
    linarith [mul_lt_mul_of_pos_left h (sub_pos.mpr ha'), mul_le_mul_of_nonneg_left hu ha.le]

/-- Arbitrary interior position, at most m terms, no capacity assumption.
    The conclusion describes the output slices in the original basis. -/
theorem question_three {s m K N : ℕ} {a : ℝ}
    (hs : s ≤ m) (hK : 0 < K) (hN : N = m*K) (ha : 0<a) (ha' : a<1)
    (x y z : Fin s → ℕ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hz : ∀ i, 0 < z i)
    (A : ∀ i, Matrix (Fin N) (Fin (x i) × Fin (z i)) ℂ)
    (B : ∀ i, Matrix (Fin (y i) × Fin (z i)) (Fin N) ℂ)
    (M : ∀ i, (Fin N → ℂ) → Matrix (Fin (x i)) (Fin (y i)) ℂ)
    (hcost : ∀ i, cost a (1-a) (x i) (y i) (z i) ≤ log (K:ℝ))
    (h : ∀ t, ∑ i, A i * (M i t ⊗ₖ (1 : Matrix (Fin (z i)) (Fin (z i)) ℂ)) * B i =
      diagonal t) :
    s=m ∧ (∀ i, x i = K ∧ y i = K ∧ z i = 1) ∧
    ∃ blocks : Fin s → Finset (Fin N), (∀ i, (blocks i).card = K) ∧
      (∀ j, ∃! i, j ∈ blocks i) ∧
      ∀ i (t : Fin N → ℂ), A i * (M i t ⊗ₖ (1 : Matrix (Fin (z i)) (Fin (z i)) ℂ)) * B i =
        diagonal (fun j => if j ∈ blocks i then t j else 0) := by
  let P := fun i => A i * (M i (fun _ => 1) ⊗ₖ (1 : Matrix (Fin (z i)) (Fin (z i)) ℂ)) * B i
  have hP : ∑ i, P i = 1 := (h _).trans diagonal_one
  have hsum0 := rk_sum P
  rw [hP, Matrix.rank_one, Fintype.card_fin] at hsum0
  have hsum := hN.ge.trans hsum0
  have rb (i) : (P i).rank ≤ x i*z i ∧ (P i).rank ≤ y i*z i := by
    constructor
    · exact (rank_mul_le_left ..).trans ((rank_mul_le_left ..).trans
        (by simpa using (A i).rank_le_card_width))
    · exact (rank_mul_le_right ..).trans (by simpa using (B i).rank_le_card_height)
  have sat (i) (hr : K ≤ (P i).rank) : x i*z i=K ∧ y i*z i=K :=
    weighted_saturation hK (hx i) (hy i) (hz i) ha ha' (hcost i)
      (hr.trans (rb i).1) (hr.trans (rb i).2)
  have bound (i) (_ : i ∈ Finset.univ) : (P i).rank ≤ K := by
    by_contra! hlt
    have hu := (rb i).1.trans (sat i hlt.le).1.le
    omega
  have e : ∑ i, (P i).rank = ∑ _ : Fin s, K := by
    apply le_antisymm (Finset.sum_le_sum bound)
    simpa using (Nat.mul_le_mul_right K hs).trans hsum
  have es : s=m := by
    have hsm : m*K ≤ s*K := by simpa [e] using hsum
    exact le_antisymm hs (Nat.le_of_mul_le_mul_right hsm hK)
  refine ⟨es, midpoint_rigidity hK (by rw [es, hN]) x y z hz A B M ?_ h⟩
  intro i
  have hi := (Finset.sum_eq_sum_iff_of_le bound).mp e i (Finset.mem_univ _)
  obtain ⟨hp,hq⟩ := sat i hi.ge
  rw [hp,hq]

#print axioms ATGSupplement.question_three
end
end ATGSupplement

