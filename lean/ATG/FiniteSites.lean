import ATG.TensorThree
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-! Tensors with a based local space at each site of a finite set.
The maps may depend on the site. Block tags are present at every site. -/
namespace ATG
open Finset PiTensorProduct
open scoped Classical
noncomputable section

variable {S : Type}

abbrev SiteTensor (I : S → Type) := PiTensorProduct ℂ (fun s => Vec (I s))
abbrev Cells (I : S → Type) := (s : S) → I s

def atSites {I J : S → Type} (A : ∀ s, Vec (I s) →ₗ[ℂ] Vec (J s)) :
    SiteTensor I →ₗ[ℂ] SiteTensor J := PiTensorProduct.map A

def tagSum {I : S → Type} [∀ s, Fintype (I s)] (X Y : SiteTensor I) :
    SiteTensor (fun s => I s ⊕ I s) :=
  atSites (fun s => fromColumns (fun i : I s => basisVec (Sum.inl i))) X +
  atSites (fun s => fromColumns (fun i : I s => basisVec (Sum.inr i))) Y

def eraseTag (I : Type) [Fintype I] : Vec (I ⊕ I) →ₗ[ℂ] Vec I :=
  fromColumns (Sum.elim basisVec basisVec)

theorem merge_sites {I : S → Type} [∀ s, Fintype (I s)] (X Y : SiteTensor I) :
    atSites (fun s => eraseTag (I s)) (tagSum X Y) = X + Y := by
  have l (s : S) : (eraseTag (I s)).comp
      (fromColumns (fun i : I s => basisVec (Sum.inl i))) = LinearMap.id := by
    apply (Pi.basisFun ℂ _).ext
    intro i
    change eraseTag (I s) (fromColumns _ (basisVec i)) = basisVec i
    simp [eraseTag]
  have r (s : S) : (eraseTag (I s)).comp
      (fromColumns (fun i : I s => basisVec (Sum.inr i))) = LinearMap.id := by
    apply (Pi.basisFun ℂ _).ext
    intro i
    change eraseTag (I s) (fromColumns _ (basisVec i)) = basisVec i
    simp [eraseTag]
  unfold tagSum atSites
  rw [map_add,← LinearMap.comp_apply,← LinearMap.comp_apply (f := PiTensorProduct.map _),
    ← PiTensorProduct.map_comp,← PiTensorProduct.map_comp]
  simp only [l,r,PiTensorProduct.map_id,LinearMap.id_apply]

variable [Fintype S] {I : S → Type} [∀ s, Fintype (I s)]

def siteBasis (I : S → Type) [∀ s, Fintype (I s)] :
    Module.Basis (Cells I) ℂ (SiteTensor I) :=
  Basis.piTensorProduct (fun s => Pi.basisFun ℂ (I s))

def siteCoeff (I : S → Type) [∀ s, Fintype (I s)] : SiteTensor I ≃ₗ[ℂ] (Cells I → ℂ) :=
  (siteBasis I).equivFun

def siteNorm (X : SiteTensor I) := Real.sqrt (∑ w, ‖siteCoeff I X w‖^2)

theorem siteBasis_pure (w : Cells I) :
    siteBasis I w = tprod ℂ (fun s => basisVec (w s)) :=
  Basis.piTensorProduct_apply _ w

variable {J : Type} [Fintype J]

def supportedTensor (f : J ↪ Cells I) := ∑ u, siteBasis I (f u)

theorem supported_coeff (f : J ↪ Cells I) (w : Cells I) :
    siteCoeff I (supportedTensor f) w = if w ∈ Set.range f then 1 else 0 := by
  simp only [supportedTensor,map_sum,Finset.sum_apply,siteCoeff,Module.Basis.equivFun_self]
  split
  next hw =>
    obtain ⟨u,rfl⟩ := hw
    simp [f.injective.eq_iff]
  next hw =>
    have e (u : J) : f u ≠ w := fun h => hw ⟨_,h⟩
    simp [e]

theorem supported_norm_sq (f : J ↪ Cells I) :
    ∑ w, ‖siteCoeff I (supportedTensor f) w‖^2 = (Fintype.card J:ℝ) := by
  have c : (univ.filter fun w => w ∈ Set.range f) = univ.map f := by
    ext w
    simp [Set.mem_range]
  simp_rw [supported_coeff]
  simp only [apply_ite norm, norm_one, norm_zero,ite_pow,one_pow,ne_eq,
    OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,← sum_filter,c]
  simp

theorem supported_norm (f : J ↪ Cells I) :
    siteNorm (supportedTensor f) = Real.sqrt (Fintype.card J) := by
  rw [siteNorm,supported_norm_sq]
