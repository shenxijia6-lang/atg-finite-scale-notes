import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Algebra.Operations

/-!
A finite degree version of the mod-two rank comparison in §4, Step 2.
Rows act on vectors in an arbitrary complex vector space. No field map
from the complex numbers to the residue field is involved.
-/
namespace ATG
open Matrix Finset
noncomputable section

variable {D V : Type} [Fintype D] [AddCommGroup V] [Module ℂ V]

theorem parity_det [DecidableEq D] (A : Matrix D D ℤ)
    (h : ∀ i j, (A i j : ZMod 2) = if i = j then 1 else 0) :
    IsUnit ((Int.castRingHom ℂ).mapMatrix A).det := by
  have id2 : (Int.castRingHom (ZMod 2)).mapMatrix A = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact h i j
  have hdet : A.det ≠ 0 := by
    intro he
    have t := (Int.castRingHom (ZMod 2)).map_det A
    rw [he, map_zero, id2, det_one] at t
    exact zero_ne_one t
  rw [← RingHom.map_det, isUnit_iff_ne_zero]
  exact Int.cast_ne_zero.mpr hdet

theorem parityRows [DecidableEq D] (S : Submodule ℂ V) (f : D → V)
    (rows : ∀ i, ∃ c : D → ℤ, (∀ j, (c j : ZMod 2) = if i = j then 1 else 0) ∧
      (∑ j, (c j : ℂ) • f j) ∈ S) : ∀ i, f i ∈ S := by
  choose c h g using rows
  let A : Matrix D D ℤ := Matrix.of c
  let M := (Int.castRingHom ℂ).mapMatrix A
  have hm : IsUnit M.det := parity_det A h
  intro i
  have eq : f i = ∑ k, M⁻¹ i k • ∑ j, M k j • f j := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.nonsing_inv_mul M hm,
      Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, mem_univ, if_true]
  rw [eq]
  exact S.sum_mem fun k _ => S.smul_mem _ (g k)

variable {I : Type} [Fintype I] [DecidableEq I]

def diag3 (a b c : I) : ℤ := if a = c ∧ b = c then 1 else 0

def ModDiag (T : I → I → I → ℤ) : Prop :=
  ∀ a b c, T a b c ≡ diag3 a b c [ZMOD 2]

theorem liftedRow [DecidableEq D] {T : I → I → I → ℤ} (hT : ModDiag T)
    (f : D → V) (e : I → I → D) (k : I) :
    ∃ c : D → ℤ, (∀ j, (c j : ZMod 2) = if e k k = j then 1 else 0) ∧
      (∑ j, (c j : ℂ) • f j) = ∑ a, ∑ b, (T a b k : ℂ) • f (e a b) := by
  refine ⟨fun j => ∑ a, ∑ b, if e a b = j then T a b k else 0, ?_, ?_⟩
  · intro j
    have t : ∀ a b, (T a b k : ZMod 2) = (diag3 a b k : ZMod 2) :=
      fun a b => (ZMod.intCast_eq_intCast_iff ..).mpr (hT a b k)
    simp only [Int.cast_sum, apply_ite Int.cast, Int.cast_zero, t, diag3, Int.cast_one]
    rw [sum_eq_single k]
    · rw [sum_eq_single k]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · intro a _ ha; simp [ha]
    · simp
  · simp only [Int.cast_sum, apply_ite Int.cast, Int.cast_zero, sum_smul, ite_smul, zero_smul]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sum_comm]
    simp
