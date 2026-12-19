import ATG.Budget
import Mathlib.Analysis.Complex.Basic

namespace ATG
noncomputable section
open Finset

-- Local coefficients of the endpoint and equality filters in the path basis.
def endpoint {R : ℕ} (a i : Fin R) : ℂ := if a = i then 1 else 0
def middle {R : ℕ} (b i j : Fin R) : ℂ := endpoint b i * endpoint b j

theorem tree3 {R : ℕ} (a b c : Fin R) :
    (∑ i, ∑ j, endpoint a i * endpoint b j * middle c i j) =
      if a = c ∧ b = c then 1 else 0 := by
  rw [sum_eq_single a, sum_eq_single b]
  · by_cases h : a = c <;> by_cases t : b = c <;> simp_all [middle, endpoint, eq_comm]
  · intro j _ hj; simp [endpoint, Ne.symm hj]
  · simp
  · intro i _ hi; simp [endpoint, Ne.symm hi]
  · simp

theorem tree4 {R : ℕ} (a b c d : Fin R) :
    (∑ i, ∑ j, ∑ k, endpoint a i * middle b i j * middle c j k * endpoint d k) =
      if a = b ∧ b = c ∧ c = d then 1 else 0 := by
  rw [sum_eq_single a, sum_eq_single b, sum_eq_single d]
  · by_cases h : a = b <;> by_cases t : b = c <;> by_cases p : c = d <;>
      simp_all [middle, endpoint, eq_comm]
  · intro k _ hk; simp [endpoint, Ne.symm hk]
  · simp
  · intro j _ hj; simp [middle, endpoint, Ne.symm hj]
  · simp
  · intro i _ hi; simp [endpoint, Ne.symm hi]
  · simp

theorem omitted {N : ℕ} {ε : ℝ} (he : 0 ≤ ε) (hs : ε < 1) :
    0 < N → 1 ≤ retain N 0 ε ∧ retain N 0 ε ≤ N ∧
      (↑(N-retain N 0 ε) : ℝ) ≤ ε^2*N := by
  intro hn
  have p : 0 < 1-ε^2 := by nlinarith
  have h : retain N 0 ε = ⌈(1-ε^2)*N⌉₊ := by simp [retain]
  rw [h]
  have s : ⌈(1-ε^2)*N⌉₊ ≤ N := Nat.ceil_le.mpr (by nlinarith [mul_nonneg (sq_nonneg ε) (Nat.cast_nonneg (α := ℝ) N)])
  refine ⟨Nat.ceil_pos.mpr (by positivity),s,?_⟩
  rw [Nat.cast_sub s]
  linarith [Nat.le_ceil ((1-ε^2)*N)]
