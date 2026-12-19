import ATG.Parity
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Field.ZMod

/-! Degree by degree, an integer relation matrix can lose rank modulo
two. The comparison is by a nonzero minor over the residue field. -/
namespace ATG
open Matrix Module Submodule
noncomputable section

variable {I J F : Type} [Fintype I] [Fintype J] [Field F]

theorem full_minor (M : Matrix I J F) :
    ∃ r : Fin M.rank → I, ∃ c : Fin M.rank → J, (M.submatrix r c).det ≠ 0 := by
  classical
  obtain ⟨U,r,hr,sr,ir⟩ := exists_linearIndependent' F M.row
  letI := Fintype.ofInjective r hr
  let A := M.submatrix r id
  have h : A.rank = M.rank := by
    rw [Matrix.rank_eq_finrank_span_row,Matrix.rank_eq_finrank_span_row M]
    exact congrArg (fun S : Submodule F (J → F) => finrank F S) sr
  have ur : Fintype.card U = M.rank := (LinearIndependent.rank_matrix
    (M := A) ir).symm.trans h
  obtain ⟨V,c,hc,sc,ic⟩ := exists_linearIndependent' F A.col
  letI := Fintype.ofInjective c hc
  have vc : Fintype.card V = M.rank := by
    rw [← h,Matrix.rank_eq_finrank_span_cols,← sc]
    exact linearIndependent_iff_card_eq_finrank_span.mp ic
  let f := (Fintype.equivFinOfCardEq ur).symm
  let g := (Fintype.equivFinOfCardEq vc).symm
  let B := A.submatrix id (c ∘ g)
  have hb : B.rank = M.rank := by
    rw [Matrix.rank_eq_finrank_span_cols]
    exact (linearIndependent_iff_card_eq_finrank_span.mp
      (ic.comp g g.injective)).symm.trans (Fintype.card_fin _)
  let P := M.submatrix (r ∘ f) (c ∘ g)
  have p : P.rank = M.rank :=
    (B.rank_submatrix f (Equiv.refl (Fin M.rank))).trans hb
  have li : LinearIndependent F P.row := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    rw [Set.finrank,← Matrix.rank_eq_finrank_span_row,p,Fintype.card_fin]
  exact ⟨_,_,isUnit_iff_ne_zero.mp
    (P.isUnit_iff_isUnit_det.mp (Matrix.linearIndependent_rows_iff_isUnit.mp li))⟩

theorem rank_over_integers (M : Matrix I J ℤ) :
    (M.map (Int.castRingHom (ZMod 2))).rank ≤ (M.map (Int.castRingHom ℂ)).rank := by
  let A := M.map (Int.castRingHom (ZMod 2))
  let B := M.map (Int.castRingHom ℂ)
  obtain ⟨r,c,h⟩ := full_minor A
  let D := M.submatrix r c
  have nz : D.det ≠ 0 := by
    intro e
    apply h
    change ((Int.castRingHom (ZMod 2)).mapMatrix D).det = 0
    rw [← RingHom.map_det,e,map_zero]
  have hc : (B.submatrix r c).det ≠ 0 := by
    change ((Int.castRingHom ℂ).mapMatrix D).det ≠ 0
    rw [← RingHom.map_det]
    exact Int.cast_ne_zero.mpr nz
  have e := (B.submatrix r c).rank_of_isUnit
    ((B.submatrix r c).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hc))
  rw [Fintype.card_fin] at e
  exact e.symm.le.trans (B.rank_submatrix_le r c)
