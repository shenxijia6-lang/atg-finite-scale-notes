import ATG.ArrayProducts

/-! Factor the target in the independent indices, including repeated
supports, singleton supports, the empty product, and zero copies. -/
namespace ATG
open Finset
open scoped Classical
noncomputable section

variable {S : Type} (Y : LabelFamily S)

def LabelFamily.splitAt (s : S) :
    Y.localAt s ≃ (∀ i, (Y.single i).localAt s) where
  toFun v i j := v ⟨i,j.property⟩
  invFun u i := u i.val ⟨(0 : Fin 1),i.property⟩
  left_inv _ := rfl
  right_inv u := by
    funext i j
    have e : j = ⟨(0 : Fin 1),j.property⟩ :=
      Subtype.ext (Subsingleton.elim (α := Fin 1) _ _)
    rw [e]

theorem LabelFamily.split_support (w : Cells Y.localAt) :
    w ∈ Set.range Y.entries ↔ ∀ i, (fun s => Y.splitAt s (w s) i) ∈
      Set.range (Y.single i).entries := by
  constructor
  · rintro ⟨u,rfl⟩ i
    exact ⟨fun _ => u i,rfl⟩
  · intro h
    choose u hu using h
    refine ⟨fun i => u i (0 : Fin 1),?_⟩
    funext s j
    exact congrFun (congrFun (hu j.val) s) ⟨(0 : Fin 1),j.property⟩

def LabelFamily.array {K : Type} [Field K] : Cells Y.localAt → K :=
  fun w => if w ∈ Set.range Y.entries then 1 else 0

variable [Fintype S] {K : Type} [Field K]

theorem LabelFamily.array_eq :
    siteCoeff _ Y.tensor = Y.array := by
  funext w
  rw [tensor,supported_coeff,array]
  split_ifs <;> rfl

omit [Fintype S] in
theorem LabelFamily.array_bundle (w : Cells Y.localAt) :
    Y.array (K := K) w = arrayBundle (fun i => (Y.single i).localAt)
      (fun i => (Y.single i).array) (fun s => Y.splitAt s (w s)) := by
  simp only [array,arrayBundle,prod_boole]
  simp [Y.split_support]

theorem ArrayPoint.labels (φ : ArrayPoint K S) :
    φ.value Y.array = ∏ i, φ.value (Y.single i).array := by
  have eq := φ.relabel (I := Y.localAt)
    (J := fun s => ∀ i, (Y.single i).localAt s) Y.splitAt Y.array _
    (fun w => Y.array_bundle w)
  exact eq.trans (φ.bundle _ _)

theorem ArrayPoint.powers (φ : ArrayPoint ℂ S) (n : ℕ) :
    φ.value (siteCoeff _ (Y.power n)) = (φ.value (siteCoeff _ Y.tensor))^n := by
  have eq : siteCoeff _ (Y.power n) = arrayPower (siteCoeff _ Y.tensor) n :=
    funext (Y.power_coeff n)
  rw [eq]
  exact φ.power _

theorem ArrayPoint.tensor_value (φ : ArrayPoint ℂ S) :
    φ.value (siteCoeff _ Y.tensor) = ∏ i, φ.value (siteCoeff _ (Y.single i).tensor) := by
  simp_rw [LabelFamily.array_eq]
  exact φ.labels Y

