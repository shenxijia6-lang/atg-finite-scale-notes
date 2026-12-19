import ATG.ReadWords

/-! The same grouped target in the finite-site and three/four-factor
tensor products, expressed via an equivalence of the product bases. -/
namespace ATG
open Finset TensorProduct Real
open scoped Classical
noncomputable section

variable {S : Type} [Fintype S] {I : S → Type} [∀ s, Fintype (I s)]
    {T C : Type} [AddCommMonoid T] [Module ℂ T] [Fintype C]

def tensorFormat (e : C ≃ Cells I) (c : T ≃ₗ[ℂ] (C → ℂ)) : SiteTensor I ≃ₗ[ℂ] T :=
  ((siteCoeff I).trans (LinearEquiv.funCongrLeft ℂ ℂ e)).trans c.symm

omit [Fintype C] in
theorem format_coord (e : C ≃ Cells I) (c : T ≃ₗ[ℂ] (C → ℂ)) (X : SiteTensor I) (u : C) :
    c (tensorFormat e c X) u = siteCoeff I X (e u) := by
  simp only [tensorFormat,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  rfl

theorem format_norm (e : C ≃ Cells I) (c : T ≃ₗ[ℂ] (C → ℂ)) (X : SiteTensor I) :
    frob c.toLinearMap (tensorFormat e c X) = siteNorm X := by
  unfold frob siteNorm
  rw [← Equiv.sum_comp e]
  simp only [LinearEquiv.coe_coe,format_coord]

variable {N d : ℕ}

def cubeCells (N : ℕ) : Cube N ≃ (Fin 3 → Fin N) where
  toFun i := ![i.1,i.2.1,i.2.2]
  invFun x := (x 0,x 1,x 2)
  left_inv _ := rfl
  right_inv x := by funext i; fin_cases i <;> rfl

def hyperCells (N : ℕ) : Hyper N ≃ (Fin 4 → Fin N) where
  toFun i := ![i.1,i.2.1,i.2.2.1,i.2.2.2]
  invFun x := (x 0,x 1,x 2,x 3)
  left_inv _ := rfl
  right_inv x := by funext i; fin_cases i <;> rfl

def tripleCoeff (N : ℕ) : Out3 N ≃ₗ[ℂ] (Cube N → ℂ) :=
  LinearEquiv.ofBijective (coeff3 N) ⟨coeff3_inj N,fun y => ⟨realize y,realize_coeff y⟩⟩

def quadCoeff (N : ℕ) : Out4 N ≃ₗ[ℂ] (Hyper N → ℂ) :=
  LinearEquiv.ofBijective (coeff4 N) ⟨coeff4_inj N,fun y => ⟨realize4 y,realize4_coeff y⟩⟩

def asTriple (N : ℕ) : SiteTensor (fun _ : Fin 3 => Fin N) ≃ₗ[ℂ] Out3 N :=
  tensorFormat (I := fun _ : Fin 3 => Fin N) (cubeCells N) (tripleCoeff N)

def asQuad (N : ℕ) : SiteTensor (fun _ : Fin 4 => Fin N) ≃ₗ[ℂ] Out4 N :=
  tensorFormat (I := fun _ : Fin 4 => Fin N) (hyperCells N) (quadCoeff N)

theorem asTriple_basis (w : Fin 3 → Fin N) :
    asTriple N (siteBasis _ w) =
      (basisVec (w 0) ⊗ₜ[ℂ] basisVec (w 1)) ⊗ₜ[ℂ] basisVec (w 2) := by
  apply coeff3_inj
  funext u
  obtain ⟨i,j,k⟩ := u
  rw [show coeff3 N (asTriple N (siteBasis _ w)) (i,j,k) = _ from
    format_coord (I := fun _ : Fin 3 => Fin N) (cubeCells N) (tripleCoeff N) (siteBasis _ w) (i,j,k)]
  have e : w = cubeCells N (i,j,k) ↔ w 0 = i ∧ w 1 = j ∧ w 2 = k := by
    constructor
    · rintro rfl; exact ⟨rfl,rfl,rfl⟩
    · rintro ⟨a,b,c⟩
      funext s; fin_cases s
      · exact a
      · exact b
      · exact c
  simp only [siteCoeff,Module.Basis.equivFun_self,coeff3_pure,basis_apply,e]
  split_ifs <;> norm_num <;> grind

theorem asQuad_basis (w : Fin 4 → Fin N) :
    asQuad N (siteBasis _ w) = ((basisVec (w 0) ⊗ₜ[ℂ] basisVec (w 1)) ⊗ₜ[ℂ]
      basisVec (w 2)) ⊗ₜ[ℂ] basisVec (w 3) := by
  apply coeff4_inj
  funext u
  obtain ⟨i,j,k,l⟩ := u
  rw [show coeff4 N (asQuad N (siteBasis _ w)) (i,j,k,l) = _ from
    format_coord (I := fun _ : Fin 4 => Fin N) (hyperCells N) (quadCoeff N) (siteBasis _ w) (i,j,k,l)]
  have e : w = hyperCells N (i,j,k,l) ↔ w 0 = i ∧ w 1 = j ∧ w 2 = k ∧ w 3 = l := by
    constructor
    · rintro rfl; exact ⟨rfl,rfl,rfl,rfl⟩
    · rintro ⟨a,b,c,d⟩
      funext s; fin_cases s
      · exact a
      · exact b
      · exact c
      · exact d
  simp only [siteCoeff,Module.Basis.equivFun_self,coeff4_pure,basis_apply,e]
  split_ifs <;> norm_num <;> grind

theorem word_target3 (hd : 1 ≤ d) (n : ℕ) :
    asTriple (d^n) (wordMap (Fin 3) hd n ((triangleLabel hd).power n)) = shared3 (d^n) := by
  change asTriple _ (wordMap (Fin 3) hd n ((commonLabel (Fin 3) hd).power n)) = _
  rw [word_relabel,commonDiagonal,map_sum,shared3]
  exact sum_congr rfl fun _ _ => asTriple_basis _

theorem word_target4 (hd : 1 ≤ d) (n : ℕ) :
    asQuad (d^n) (wordMap (Fin 4) hd n ((commonLabel (Fin 4) hd).power n)) = shared4 (d^n) := by
  rw [word_relabel,commonDiagonal,map_sum,shared4]
  exact sum_congr rfl fun _ _ => asQuad_basis _
