import ATG.Grid
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Prefix cuts in the four-point proof. A square minor obtained by retaining
equal labels on each side is the identity modulo two. Factorizing it through
the crossing labels suffices to bound their number. -/
namespace ATG
open Matrix Finset
noncomputable section

variable {R x y z : ℕ}

theorem prefix_minor {J : Type} [Fintype J] (A : Matrix (Fin R) J ℂ)
    (B : Matrix J (Fin R) ℂ)
    (h : ∀ i j, ∃ t : ℤ, (t : ℂ) = (A*B) i j ∧ t ≡ (if i = j then 1 else 0) [ZMOD 2]) :
    R ≤ Fintype.card J := by
  choose t eq id using h
  let M : Matrix (Fin R) (Fin R) ℤ := .of t
  have det := parity_det M (fun i j => by
    have e := (ZMod.intCast_eq_intCast_iff _ _ 2).mpr (id i j)
    simpa only [M,Matrix.of_apply,Int.cast_ite,Int.cast_one,Int.cast_zero] using e)
  have e : (Int.castRingHom ℂ).mapMatrix M = A * B := by
    ext i j
    exact eq i j
  rw [e] at det
  have rank := (A*B).rank_of_isUnit ((A*B).isUnit_iff_isUnit_det.mpr det)
  rw [Fintype.card_fin] at rank
  exact rank.symm.le.trans ((rank_mul_le_left A B).trans A.rank_le_card_width)

theorem Tri.left_cut (t : Tri (Fin R) x y z)
    (h : ∀ i j, ∃ m : ℤ, (m : ℂ) = t.value i j j ∧ m ≡ (if i = j then 1 else 0) [ZMOD 2]) :
    R ≤ x*z := by
  let A : Matrix (Fin R) (Fin x × Fin z) ℂ := .of fun i p => t.left i p.1 p.2
  let B : Matrix (Fin x × Fin z) (Fin R) ℂ := .of fun p j =>
    ∑ d, t.right j p.2 d * t.out j p.1 d
  have e (i j) : (A*B) i j = t.value i j j := by
    simp only [Matrix.mul_apply,Fintype.sum_prod_type,A,B,Matrix.of_apply,Tri.value,
      mul_sum,mul_assoc]
    exact sum_congr rfl fun _ _ => sum_comm
  simpa using prefix_minor A B (fun i j => by rw [e]; exact h i j)

theorem Tri.right_cut (t : Tri (Fin R) x y z)
    (h : ∀ i j, ∃ m : ℤ, (m : ℂ) = t.value i j i ∧ m ≡ (if i = j then 1 else 0) [ZMOD 2]) :
    R ≤ y*z := by
  let A : Matrix (Fin R) (Fin y × Fin z) ℂ := .of fun i p =>
    ∑ d, t.left i d p.2 * t.out i d p.1
  let B : Matrix (Fin y × Fin z) (Fin R) ℂ := .of fun p j => t.right j p.2 p.1
  have e (i j) : (A*B) i j = t.value i j i := by
    simp only [Matrix.mul_apply,Fintype.sum_prod_type,A,B,Matrix.of_apply,Tri.value,sum_mul]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro d _
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro l _
    ring
  simpa using prefix_minor A B (fun i j => by rw [e]; exact h i j)
