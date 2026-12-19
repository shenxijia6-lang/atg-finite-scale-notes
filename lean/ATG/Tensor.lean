import ATG.Grouping
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! Based tensor products and the coordinate arrays used for the estimates. -/
namespace ATG
open TensorProduct Finset
noncomputable section

abbrev Vec (I : Type) := I → ℂ
abbrev Tensor2 (I J : Type) := Vec I ⊗[ℂ] Vec J
abbrev Tensor3 (I J K : Type) := Tensor2 I J ⊗[ℂ] Vec K
abbrev Tensor4 (I J K L : Type) := Tensor3 I J K ⊗[ℂ] Vec L
abbrev V (n : ℕ) := Vec (Fin n)

def basisVec {I : Type} [Fintype I] (i : I) := Pi.basisFun ℂ I i

theorem basis_apply {I : Type} [Fintype I] [DecidableEq I] (i j : I) :
    basisVec i j = if j = i then 1 else 0 := by simp [basisVec,Pi.single_apply]

def fromColumns {I J : Type} [Fintype I] (f : I → Vec J) : Vec I →ₗ[ℂ] Vec J :=
  (Pi.basisFun ℂ I).constr ℂ f

@[simp] theorem columns_basis {I J : Type} [Fintype I] (f : I → Vec J) (i : I) :
    fromColumns f (basisVec i) = f i := by
  unfold fromColumns basisVec
  exact Module.Basis.constr_basis _ _ _ _

variable {N : ℕ}

def toRows (M : Type) [AddCommGroup M] [Module ℂ M] (N : ℕ) :
    M ⊗[ℂ] V N ≃ₗ[ℂ] Fin N → M := piScalarRight ℂ ℂ M (Fin N)

theorem toRows_pure {M : Type} [AddCommGroup M] [Module ℂ M] (x : M) (y : V N) (i : Fin N) :
    toRows M N (x ⊗ₜ[ℂ] y) i = y i • x := by
  rw [toRows,piScalarRight_apply,piScalarRightHom_tmul]

abbrev Out3 (N : ℕ) := Tensor3 (Fin N) (Fin N) (Fin N)
abbrev Out4 (N : ℕ) := Tensor4 (Fin N) (Fin N) (Fin N) (Fin N)

def coeff3 (N : ℕ) : Out3 N →ₗ[ℂ] (Cube N → ℂ) where
  toFun t p := toRows (V N) N (toRows _ N t p.2.2) p.2.1 p.1
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

def coeff4 (N : ℕ) : Out4 N →ₗ[ℂ] (Hyper N → ℂ) where
  toFun t p := coeff3 N (toRows _ N t p.2.2.2) (p.1,p.2.1,p.2.2.1)
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

theorem coeff3_inj (N : ℕ) : Function.Injective (coeff3 N) := by
  intro x y h
  apply (toRows _ N).injective
  funext k
  apply (toRows _ N).injective
  funext j i
  exact congrFun h (i,j,k)

theorem coeff4_inj (N : ℕ) : Function.Injective (coeff4 N) := by
  intro x y h
  apply (toRows (Out3 N) N).injective
  funext l
  apply coeff3_inj
  funext w; obtain ⟨i,j,k⟩ := w
  exact congrFun h (i,j,k,l)

theorem coeff3_pure (x y z : V N) (i j k : Fin N) :
    coeff3 N ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) (i,j,k) = x i * y j * z k := by
  simp [coeff3,toRows_pure]
  ring

theorem coeff4_pure (x y z t : V N) (i j k l : Fin N) :
    coeff4 N (((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) ⊗ₜ[ℂ] t) (i,j,k,l) = x i * y j * z k * t l := by
  simp [coeff4,toRows_pure,coeff3_pure]
  ring

def shared3 (N : ℕ) : Out3 N := ∑ i : Fin N,
  (basisVec i ⊗ₜ[ℂ] basisVec i) ⊗ₜ[ℂ] basisVec i

def shared4 (N : ℕ) : Out4 N := ∑ i : Fin N,
  ((basisVec i ⊗ₜ[ℂ] basisVec i) ⊗ₜ[ℂ] basisVec i) ⊗ₜ[ℂ] basisVec i

theorem shared3_coeff (N : ℕ) (p : Cube N) :
    coeff3 N (shared3 N) p = (diagonal3 N p : ℂ) := by
  obtain ⟨i,j,k⟩ := p
  rw [shared3,map_sum, Finset.sum_apply, sum_eq_single k]
  · simp [coeff3_pure,basis_apply,diagonal3,diag3,ite_and]; split_ifs <;> rfl
  · intro l _ h; simp [coeff3_pure,basis_apply,Ne.symm h]
  · simp

theorem shared4_coeff (N : ℕ) (p : Hyper N) :
    coeff4 N (shared4 N) p = (diagonal4 N p : ℂ) := by
  obtain ⟨i,j,k,l⟩ := p
  rw [shared4,map_sum, Finset.sum_apply, sum_eq_single l]
  · simp only [coeff4_pure,basis_apply,diagonal4]
    split_ifs <;> simp_all
  · intro s _ h; simp [coeff4_pure,basis_apply,Ne.symm h]
  · simp
