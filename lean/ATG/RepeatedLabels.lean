import ATG.LabelExpansion

/-! A grouped n-fold power is itself one product of shared labels.
flatten the pair (copy, label) to a single finite label set. -/
namespace ATG
open Real Finset
open scoped Classical
noncomputable section

variable {S : Type} (Y : LabelFamily S) (n : ℕ)

def LabelFamily.repeated : LabelFamily S where
  count := n * Y.count
  d j := Y.d (finProdFinEquiv.symm j).2
  pos j := Y.pos (finProdFinEquiv.symm j).2
  readers j := Y.readers (finProdFinEquiv.symm j).2
  used j := Y.used (finProdFinEquiv.symm j).2

def unpackPair {α β : Type} (I : β → Type) :
    (α → ∀ b, I b) ≃ (∀ u : α × β, I u.2) where
  toFun f u := f u.1 u.2
  invFun g a b := g (a,b)
  left_inv _ := rfl
  right_inv _ := rfl

def repeatedChoices : (Fin n → Y.Choices) ≃ (Y.repeated n).Choices :=
  (unpackPair (fun i => Fin (Y.d i))).trans
    (Equiv.piCongrLeft' (fun u : Fin n × Fin Y.count => Fin (Y.d u.2)) finProdFinEquiv)

def repeatedSlots (s : S) :
    (Fin n × {i // s ∈ Y.readers i}) ≃ {j // s ∈ (Y.repeated n).readers j} where
  toFun u := ⟨finProdFinEquiv (u.1,u.2.val),by simp [LabelFamily.repeated,u.2.property]⟩
  invFun j := ((finProdFinEquiv.symm j.val).1,⟨(finProdFinEquiv.symm j.val).2,j.property⟩)
  left_inv u := by
    apply Prod.ext
    · exact congrArg (fun x : Fin n × Fin Y.count => x.1) (finProdFinEquiv.symm_apply_apply (u.1,u.2.val))
    · exact Subtype.ext (congrArg (fun x : Fin n × Fin Y.count => x.2) (finProdFinEquiv.symm_apply_apply (u.1,u.2.val)))
  right_inv j := Subtype.ext (finProdFinEquiv.apply_symm_apply j.val)

def repeatedAt (s : S) : Y.localPower n s ≃ (Y.repeated n).localAt s :=
  (unpackPair (fun i : {i // s ∈ Y.readers i} => Fin (Y.d i))).trans
    (Equiv.piCongrLeft' (fun u : Fin n × {i // s ∈ Y.readers i} =>
      Fin (Y.d u.2.val)) (repeatedSlots Y n s))

theorem repeated_readers (v : Fin n → Y.Choices) (s : S) :
    repeatedAt Y n s (Y.powerEntries n v s) = (Y.repeated n).entries (repeatedChoices Y n v) s := rfl

theorem repeated_weight (P : S ↪ Plane) :
    (Y.repeated n).weight P = Y.powerWeight P n := by
  change (∑ j : Fin (n*Y.count), Y.weights P (finProdFinEquiv.symm j).2) = _
  rw [← Equiv.sum_comp (finProdFinEquiv (m := n) (n := Y.count)),
    Fintype.sum_prod_type]
  simp [LabelFamily.powerWeight,LabelFamily.weight]

theorem repeated_star (P : S ↪ Plane) :
    (fun o => (Y.repeated n).starSum P o - (Y.repeated n).weight P) = Y.starCost P n := by
  funext o
  rw [repeated_weight,LabelFamily.starSum]
  change (∑ j : Fin (n*Y.count), B (Y.d (finProdFinEquiv.symm j).2) *
    ∑ s ∈ Y.readers (finProdFinEquiv.symm j).2, length o (P s)) - Y.powerWeight P n = _
  rw [← Equiv.sum_comp
    (finProdFinEquiv (m := n) (n := Y.count)),Fintype.sum_prod_type]
  simp [LabelFamily.starCost,LabelFamily.starSum]

variable [Fintype S]

theorem repeated_tensor :
    atSites (fun s => (renameBasis (repeatedAt Y n s)).toLinearMap) (Y.power n) =
      (Y.repeated n).tensor := by
  rw [LabelFamily.power,LabelFamily.tensor,supportedTensor,supportedTensor,
    ← Equiv.sum_comp (repeatedChoices Y n),map_sum]
  apply sum_congr rfl
  intro v _
  simp only [siteBasis_pure,atSites,PiTensorProduct.map_tprod,LinearEquiv.coe_coe,rename_column,
    repeated_readers]

