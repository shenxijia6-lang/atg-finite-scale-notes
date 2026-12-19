import ATG.ArrayLaws
import ATG.TriangleWires

/-! Binary multiplicativity implies the finite product and power laws.
The empty product uses only the scalar unit. -/
namespace ATG
open Finset
open scoped Classical
noncomputable section

variable {S K : Type} [Fintype S] [Field K] {n : ℕ}

def arrayBundle (I : Fin n → S → Type) (X : ∀ i, Cells (I i) → K) :
    Cells (fun s => ∀ i, I i s) → K :=
  fun w => ∏ i, X i (fun s => w s i)

theorem ArrayPoint.bundle (φ : ArrayPoint K S)
    (I : Fin n → S → Type) [∀ i s, Fintype (I i s)] (X : ∀ i, Cells (I i) → K) :
    φ.value (arrayBundle I X) = ∏ i, φ.value (X i) := by
  induction n with
  | zero =>
    let e := fun s => Equiv.ofUnique (∀ i : Fin 0, I i s) Unit
    refine (φ.relabel e _ (fun _ => 1) ?_).trans ?_
    · intro w; simp [arrayBundle]
    · simp [φ.unit]
  | succ n ih =>
    let J := fun i : Fin n => I i.succ
    let Y := fun i : Fin n => X i.succ
    let e := fun s : S => (Fin.consEquiv (fun i => I i s)).symm
    refine (φ.relabel e _ (arrayProduct (X 0) (arrayBundle J Y)) ?_).trans ?_
    · intro w
      rw [arrayBundle,Fin.prod_univ_succ]
      rfl
    · rw [φ.mul,ih J Y,Fin.prod_univ_succ]

variable {I J : S → Type} [∀ s, Fintype (I s)] [∀ s, Fintype (J s)]

theorem ArrayPoint.value_instances (φ : ArrayPoint K S) {L : S → Type}
    (i j : ∀ s, Fintype (L s)) (X : Cells L → K) :
    @ArrayPoint.value K S _ _ φ L i X = @ArrayPoint.value K S _ _ φ L j X := by
  rw [Subsingleton.elim i j]

theorem ArrayPoint.power (φ : ArrayPoint K S) (X : Cells I → K) :
    φ.value (arrayPower X n) = (φ.value X)^n := by
  have h := φ.bundle (fun _ : Fin n => I) (fun _ => X)
  rw [prod_const,card_fin] at h
  exact (φ.value_instances _ _ _).trans h

theorem arrayAct_coeff (A : ∀ s, Vec (I s) →ₗ[ℂ] Vec (J s)) (X : SiteTensor I) :
    siteCoeff _ (atSites A X) =
      arrayAct (fun s i j => A s (basisVec i) j) (siteCoeff _ X) := by
  funext w
  conv_lhs => rw [← (siteBasis _).sum_equivFun X]
  simp only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,siteBasis_pure,atSites,
    PiTensorProduct.map_tprod,siteCoeff_pure,smul_eq_mul]
  rfl

theorem array_inclusion (f : ∀ s, I s → J s) (X : SiteTensor I) :
    siteCoeff _ (atSites (fun s => fromColumns (fun i => basisVec (f s i))) X) =
      arrayAct (copyMatrix f) (siteCoeff _ X) := by
  rw [arrayAct_coeff]
  simp only [columns_basis,basis_apply]
  rfl

theorem array_direct (X Y : SiteTensor I) :
    siteCoeff _ (tagSum X Y) = arraySum (siteCoeff _ X) (siteCoeff _ Y) := by
  rw [tagSum,map_add,array_inclusion,array_inclusion]
  rfl

theorem array_cell (w : Cells I) (c : ℂ) :
    siteCoeff _ (c • siteBasis I w) = arrayCell w c := by
  funext v
  simp only [siteCoeff,map_smul,Pi.smul_apply,Module.Basis.equivFun_self,smul_eq_mul,arrayCell]
  split_ifs <;> simp_all

