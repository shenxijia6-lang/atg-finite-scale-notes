import ATG.CenterSpecialization

/-! Pointwise relabelling of actual tensor powers of a common label.
Each alphabet word is sent to the same new label at every reader. -/
namespace ATG
open Finset PiTensorProduct
open scoped Classical
noncomputable section

variable {S : Type} [Fintype S] [Nonempty S] {d : ℕ} (hd : 1 ≤ d) (n : ℕ)

abbrev commonLabel (S : Type) [Fintype S] [Nonempty S] {d : ℕ} (hd : 1 ≤ d) : LabelFamily S where
  count := 1
  d _ := d
  pos _ := hd
  readers _ := univ
  used _ := univ_nonempty

def commonWord (S : Type) [Fintype S] [Nonempty S] (hd : 1 ≤ d) (n : ℕ) :
    (Fin n → (commonLabel S hd).Choices) ≃ Fin (d^n) where
  toFun w := reindex d n (fun k => w k (0 : Fin 1))
  invFun i k _ := (reindex d n).symm i k
  left_inv w := by
    funext k j
    simp only [Equiv.symm_apply_apply]
    have e : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [e]
  right_inv i := (reindex d n).apply_symm_apply _

def wordAt (hd : 1 ≤ d) (n : ℕ) (s : S) :
    (commonLabel S hd).localPower n s ≃ Fin (d^n) where
  toFun w := reindex d n (fun k => w k ⟨(0 : Fin 1),mem_univ _⟩)
  invFun i k _ := (reindex d n).symm i k
  left_inv w := by
    funext k j
    simp only [Equiv.symm_apply_apply]
    have e : j = ⟨(0 : Fin 1),mem_univ _⟩ := Subtype.ext (Subsingleton.elim (α := Fin 1) _ _)
    rw [e]
  right_inv i := (reindex d n).apply_symm_apply _

def renameBasis {X Y : Type} (e : X ≃ Y) : Vec X ≃ₗ[ℂ] Vec Y :=
  LinearEquiv.funCongrLeft ℂ ℂ e.symm

theorem rename_column {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) (i : X) :
    renameBasis e (basisVec i) = basisVec (e i) := by
  funext j
  change basisVec i (e.symm j) = basisVec (e i) j
  rw [basis_apply,basis_apply,Equiv.symm_apply_eq]

def commonDiagonal (S : Type) [Fintype S] (D : ℕ) :
    SiteTensor (fun _ : S => Fin D) := ∑ i, siteBasis _ (fun _ => i)

def wordMap (S : Type) [Fintype S] [Nonempty S] (hd : 1 ≤ d) (n : ℕ) :=
  PiTensorProduct.congr (fun s : S => renameBasis (wordAt hd n s))

theorem word_relabel (S : Type) [Fintype S] [Nonempty S] (hd : 1 ≤ d) (n : ℕ) :
    wordMap S hd n ((commonLabel S hd).power n) = commonDiagonal S (d^n) := by
  unfold commonDiagonal LabelFamily.power supportedTensor wordMap
  rw [← Equiv.sum_comp (commonWord S hd n),map_sum]
  apply sum_congr rfl
  intro w _
  simp only [siteBasis_pure,PiTensorProduct.congr_tprod,rename_column]
  rfl

theorem word_naturality {I : S → Type}
    (A : ∀ s : S, Vec ((commonLabel S hd).localPower n s) →ₗ[ℂ] Vec (I s)) :
    atSites A ((commonLabel S hd).power n) =
      atSites (fun s => (A s).comp (renameBasis (wordAt hd n s)).symm.toLinearMap)
        (commonDiagonal S (d^n)) := by
  rw [← word_relabel S hd n]
  unfold atSites wordMap
  have e (s : S) :
      ((A s).comp (renameBasis (wordAt hd n s)).symm.toLinearMap).comp
        (renameBasis (wordAt hd n s)).toLinearMap = A s := by ext; simp
  change _ = (PiTensorProduct.map _)
    (PiTensorProduct.map (fun s => (renameBasis (wordAt hd n s)).toLinearMap) _)
  rw [← LinearMap.comp_apply,← PiTensorProduct.map_comp]
  simp_rw [e]
