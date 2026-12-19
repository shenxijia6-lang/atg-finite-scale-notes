import ATG.TensorThree
import ATG.TensorFour

namespace ATG
open Finset Real
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

def coalesce (w : I → ℕ) : ((i : I) → Fin (w i)) ≃ Fin (∏ i, w i) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_pi])

theorem parallel_line (w : I → ℕ) (x y : (i : I) → Fin (w i)) :
    (∏ i, if x i = y i then (1:ℂ) else 0) =
      if coalesce w x = coalesce w y then 1 else 0 := by
  rw [prod_boole]
  simp [(coalesce w).injective.eq_iff,funext_iff]

omit [DecidableEq I] in
theorem parallel_cost (w : I → ℕ) (hw : ∀ i, 0 < w i) (d : ℝ) :
    (∑ i, d*B (w i)) = d*B (∏ i,w i) := by
  unfold B bits
  rw [← mul_sum, Nat.cast_prod, Real.log_prod, Finset.sum_div]
  exact fun i _ => by exact_mod_cast (hw i).ne'

def reindex (d n : ℕ) : (Fin n → Fin d) ≃ Fin (d^n) :=
  Fintype.equivFinOfCardEq (by simp)

theorem repeat_three {d n : ℕ} (x y z : Fin n → Fin d) :
    (∏ i, diag3 (x i) (y i) (z i)) =
      diag3 (reindex d n x) (reindex d n y) (reindex d n z) := by
  unfold diag3
  rw [prod_boole]
  simp [(reindex d n).injective.eq_iff,funext_iff,forall_and]

theorem repeat_four {d n : ℕ} (x y z w : Fin n → Fin d) :
    (∏ i, diagonal4 d (x i,y i,z i,w i)) =
      diagonal4 (d^n) (reindex d n x,reindex d n y,reindex d n z,reindex d n w) := by
  unfold diagonal4
  rw [prod_boole]
  simp [(reindex d n).injective.eq_iff,funext_iff,forall_and]
