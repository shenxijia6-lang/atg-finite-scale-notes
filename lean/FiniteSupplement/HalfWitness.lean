import FiniteSupplement.HalfCuts
import Mathlib.Tactic.Module

/-! Lines 122–129, with the particular local maps and the two errors
named as tensor terms. Indices 1,2,3 of the text become 0,1,2 here. -/
namespace ATG.FiniteSupplement
open TensorProduct Finset
noncomputable section

def unitEntry (i j k : Fin 3) : Out3 3 :=
  (basisVec i ⊗ₜ[ℂ] basisVec j) ⊗ₜ[ℂ] basisVec k

def halfMaps : Maps3 3 2 3 1 where
  A := fromColumns fun p => ![basisVec 0 - (2:ℂ) • basisVec 1, basisVec 2] p.1
  B := fromColumns fun p => basisVec p.2
  C := fromColumns fun p =>
    ![![basisVec 0, (-(1/2):ℂ) • basisVec 1, 0], ![0, 0, basisVec 2]] p.1 p.2

theorem half_expansion :
    halfMaps.output = unitEntry 0 0 0 - (2:ℂ) • unitEntry 1 0 0 -
      (1/2:ℂ) • unitEntry 0 1 1 + unitEntry 1 1 1 + unitEntry 2 2 2 := by
  simp only [Maps3.output,halfMaps,wires3,Fin.sum_univ_two,Fin.sum_univ_three,
    Fin.sum_univ_one, map_add, map_tmul, columns_basis, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, tmul_zero, add_zero, zero_add,
    Matrix.head_cons, Matrix.tail_cons, sub_tmul, smul_tmul, tmul_smul, unitEntry]
  module

theorem half_decomposition :
    shared3 3 = halfMaps.output + (2:ℂ) • unitEntry 1 0 0 +
      (1/2:ℂ) • unitEntry 0 1 1 := by
  rw [half_expansion,shared3,Fin.sum_univ_three]
  unfold unitEntry
  abel

theorem unitEntry_coeff (i j k : Fin 3) (p : Cube 3) :
    coeff3 3 (unitEntry i j k) p = if p = (i,j,k) then 1 else 0 := by
  obtain ⟨a,b,c⟩ := p
  simp [unitEntry,coeff3_pure,basis_apply,ite_and]
  split_ifs <;> rfl

theorem specified_errors :
    HalfData halfMaps.output ((2:ℂ) • unitEntry 1 0 0) ((1/2:ℂ) • unitEntry 0 1 1) ∧
    frob (coeff3 3) ((1/2:ℂ) • unitEntry 0 1 1) = 1/2 := by
  let g := fun p : Cube 3 => if p = (1,0,0) then (1:ℤ) else 0
  let l := fun p : Cube 3 => if p = (0,1,1) then (1:ℤ) else 0
  have hg (p) : coeff3 3 ((2:ℂ) • unitEntry 1 0 0) p = (2:ℂ)*g p := by
    simp [map_smul,unitEntry_coeff,g]
  have hl (p) : coeff3 3 ((1/2:ℂ) • unitEntry 0 1 1) p = (l p:ℂ)/2 := by
    simp [map_smul,unitEntry_coeff,l,ite_div]
  constructor
  · apply (half_fixed ..).mpr
    refine ⟨g,l,hg,hl,by simp [l,ite_pow],?_⟩
    intro p
    rw [← shared3_coeff,half_decomposition,map_add,map_add,Pi.add_apply,Pi.add_apply,hg,hl]
    ring
  · rw [frob]
    simp only [hl]
    simp [l,ite_div,apply_ite norm,ite_pow]

theorem half_explicit_optimum :
    HalfData halfMaps.output ((2:ℂ) • unitEntry 1 0 0) ((1/2:ℂ) • unitEntry 0 1 1) ∧
    (cuts3 (coeff3 3 halfMaps.output)).1 = 2 ∧
    (cuts3 (coeff3 3 halfMaps.output)).2.1 = 3 ∧
    cost3 (1/2) 0 2 3 1 = F3 (1/2) false 3 1 1 1 (halfBudget 3) 0 := by
  have lo := half_cuts _ _ _ specified_errors.1
  have up := cuts3_mono halfMaps.A halfMaps.B halfMaps.C (wires3 2 3 1)
  rw [wires3_ranks (by decide) (by decide) (by decide)] at up
  have u : (cuts3 (coeff3 3 halfMaps.output)).1 ≤ 2 := up.1
  have v : (cuts3 (coeff3 3 halfMaps.output)).2.1 ≤ 3 := up.2.1
  have r := lo.2.2.1.resolve_left (by omega)
  obtain ⟨_,_,_,_,c⟩ := half_minimum.2.2
  exact ⟨specified_errors.1, le_antisymm u lo.1, le_antisymm v r,c.trans half_value.symm⟩

end
end ATG.FiniteSupplement
