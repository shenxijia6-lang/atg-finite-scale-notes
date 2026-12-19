import ATG.GradeBridge
import ATG.Budget

namespace ATG
open Filter Topology Finset Module
noncomputable section

variable {I P D K : Type} [Fintype I] [DecidableEq I] [Fintype P] [Fintype D]
  [CommRing K] [Algebra ℂ K] {u v : I → K} {r : P → K} {T : I → I → I → ℤ}
  {x : D → K} {s : ℝ}

theorem hilbert_compare (hT : ModDiag T)
    (eqn : ∀ i, equation T u v i ∈ relSpace r * linSpace u v r)
    (hx : AlgebraicIndependent ℂ x) (lin : ∀ i, x i ∈ linSpace u v r)
    (hs : 0 < s) (hs' : s < 1) :
    (1-s)^Fintype.card P * ((1-s)⁻¹)^Fintype.card D ≤ ((1+s)/(1-s))^Fintype.card I :=
  (output_series_lower eqn hx lin hs hs').trans (output_by_degree hT hs hs')

theorem hilbert_capacity {A : ℕ} (hT : ModDiag T)
    (eqn : ∀ i, equation T u v i ∈ relSpace r * linSpace u v r)
    (hx : AlgebraicIndependent ℂ x) (lin : ∀ i, x i ∈ linSpace u v r)
    (card : Fintype.card D + A = Fintype.card P + (Fintype.card I + Fintype.card I)) :
    Fintype.card I ≤ A := by
  apply seriesBudget
  intro t ht ht'
  have h := hilbert_compare hT eqn hx lin (sub_pos.mpr ht') (by linarith)
  rw [sub_sub_cancel,show 1+(1-t) = 2-t by ring, inv_pow,← div_eq_mul_inv,div_pow] at h
  have w := (div_le_div_iff₀ (by positivity) (by positivity)).mp h
  apply (mul_le_mul_iff_right₀ (pow_pos ht (Fintype.card D))).mp
  calc
    t^Fintype.card D*t^A = t^Fintype.card P*t^Fintype.card I*t^Fintype.card I := by
      rw [← pow_add,card,pow_add,pow_add,mul_assoc]
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_right w (pow_pos ht (Fintype.card I)).le).trans_eq
      ring
