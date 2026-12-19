import ATG.Degree

/-! Multiplying an output equation by a monomial in u,v yields the
row needed for the cumulative degree comparison. -/
namespace ATG
open Finset Submodule
noncomputable section
variable {I P K : Type} [Fintype I] [Fintype P] [CommRing K] [Algebra ℂ K]

def equation (T : I → I → I → ℤ) (u v : I → K) (k : I) : K :=
  ∑ a, ∑ b, (T a b k : ℂ) • (u a * v b)

omit [Fintype P] in
theorem mixed_row [DecidableEq I] {T : I → I → I → ℤ}
    {u v : I → K} {r : P → K}
    (h : ∀ k, equation T u v k ∈ relSpace r * linSpace u v r)
    {n : ℕ} (a b : I → ℕ) (k : I) (w : wt a + 1 + (wt b + 1) ≤ n+1) :
    (∑ i, ∑ j, (T i j k : ℂ) • (mon u (inc a i) * mon v (inc b j))) ∈
      relSpace r * linSpace u v r ^ n := by
  have e : (∑ i, ∑ j, (T i j k : ℂ) • (mon u (inc a i) * mon v (inc b j))) =
      equation T u v k * (mon u a * mon v b) := by
    simp only [equation, sum_mul, smul_mul_assoc, mon_inc]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    congr 1
    ring
  rw [e]
  have hm := mul_mem_mul (mon_power u (lin_u u v r) a) (mon_power v (lin_v u v r) b)
  have t := mul_mem_mul (h k) hm
  rw [mul_assoc, ← pow_add, ← pow_succ'] at t
  exact (mul_le_mul_right (pow_le_pow_right₀ (one_le.mpr (lin_one u v r))
    (show wt a + wt b + 1 ≤ n by omega)) (relSpace r)) t
