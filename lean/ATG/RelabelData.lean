import ATG.RepeatedLabels
import ATG.PlaneRestriction
import ATG.ProductProjection

/-! Local permutations preserve the exact tensor equation, both grids,
relative error, whole-plane supremum and Frobenius cosine. -/
namespace ATG
open Real Finset
open scoped Classical
noncomputable section

variable {S : Type} [Fintype S] {I J : S → Type}
    (e : ∀ s, I s ≃ J s)

def relabelSites := atSites (fun s => (renameBasis (e s)).toLinearMap)

variable [∀ s, Fintype (I s)] [∀ s, Fintype (J s)]

theorem relabelSites_basis (w : Cells I) :
    relabelSites e (siteBasis _ w) = siteBasis _ (Equiv.piCongrRight e w) := by
  simp only [siteBasis_pure,relabelSites,atSites,PiTensorProduct.map_tprod,
    LinearEquiv.coe_coe,rename_column]
  rfl

theorem relabelSites_coeff (X : SiteTensor I) (w : Cells J) :
    siteCoeff J (relabelSites e X) w = siteCoeff I X ((Equiv.piCongrRight e).symm w) := by
  conv_lhs => rw [← (siteBasis _).sum_equivFun X]
  simp only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,relabelSites_basis,siteCoeff,
    Module.Basis.equivFun_self,smul_eq_mul,← Equiv.eq_symm_apply,mul_ite,mul_one,mul_zero]
  simp

theorem relabelSites_norm (X : SiteTensor I) :
    siteNorm (relabelSites e X) = siteNorm X := by
  simp only [siteNorm,relabelSites_coeff]
  exact congrArg Real.sqrt (Equiv.sum_comp (Equiv.piCongrRight e).symm (fun w => ‖siteCoeff _ X w‖^2))

theorem relabelSites_cosine (X T : SiteTensor I) :
    absoluteCosine (frobeniusVector (relabelSites e X)) (frobeniusVector (relabelSites e T)) =
      absoluteCosine (frobeniusVector X) (frobeniusVector T) := by
  have g : inner ℂ (frobeniusVector (relabelSites e X)) (frobeniusVector (relabelSites e T)) =
      inner ℂ (frobeniusVector X) (frobeniusVector T) := by
    simp only [PiLp.inner_apply,frobeniusVector,relabelSites_coeff]
    exact Equiv.sum_comp (Equiv.piCongrRight e).symm (fun w => inner ℂ (siteCoeff I X w) (siteCoeff I T w))
  rw [absoluteCosine,absoluteCosine,g,frobeniusVector_norm,frobeniusVector_norm,
    frobeniusVector_norm,frobeniusVector_norm,relabelSites_norm,relabelSites_norm]

theorem relabelSites_evaluation [Nonempty S] (P : S ↪ Plane) (X : SiteTensor I) :
    allPlaneValue P (relabelSites e X) = allPlaneValue P X := by
  have h (H : CompatiblePlane ℂ) :
      H.evaluate P (siteCoeff _ (relabelSites e X)) = H.evaluate P (siteCoeff _ X) := by
    let j := Function.Embedding.refl S
    have eq : siteCoeff _ (relabelSites e X) =
        extendSites (I := I) (J := J) j (fun s => (e s).symm) (siteCoeff _ X) :=
      funext (relabelSites_coeff e X)
    rw [eq]
    exact H.trivial P P j (fun _ => rfl) _ (fun t ht => False.elim (ht ⟨t,rfl⟩)) _
  simp only [allPlaneValue,h]

variable (Y : LabelFamily S) (n : ℕ)

def repeatMap := relabelSites (repeatedAt Y n)

theorem repeatMap_target : repeatMap Y n (Y.power n) = (Y.repeated n).tensor :=
  repeated_tensor Y n

theorem repeatMap_norm (X : SiteTensor (Y.localPower n)) :
    siteNorm (repeatMap Y n X) = siteNorm X := relabelSites_norm (repeatedAt Y n) X

theorem repeated_norm : siteNorm (Y.repeated n).tensor = siteNorm (Y.power n) := by
  rw [← repeatMap_target,repeatMap_norm]

theorem repeated_cosine (X : SiteTensor (Y.localPower n)) :
    absoluteCosine (frobeniusVector (Y.repeated n).tensor) (frobeniusVector (repeatMap Y n X)) =
      absoluteCosine (frobeniusVector (Y.power n)) (frobeniusVector X) := by
  rw [← repeatMap_target]
  exact relabelSites_cosine _ _ _

