import ATG.PlaneSystems

/-! Normalization of the whole set follows by applying the shared
label law to a single binary diagonal. The ordinary value of that
diagonal is two by distinct blocks at every site. -/
namespace ATG
open Finset
open scoped Classical
noncomputable section

variable {K S : Type} [Field K] [Fintype S] [Nonempty S]

abbrev pairLabel (S : Type) [Fintype S] [Nonempty S] :=
  commonLabel S (show 1 ≤ 2 by decide)

def pairAlphabet : Fin 2 ≃ (Unit ⊕ Unit) := Fintype.equivOfCardEq (by simp)

def pairReader (s : S) : (pairLabel S).localAt s ≃ Fin 2 where
  toFun w := w ⟨(0 : Fin 1),mem_univ _⟩
  invFun i _ := i
  left_inv w := by
    funext i
    have e : i = ⟨(0 : Fin 1),mem_univ _⟩ :=
      Subtype.ext (Subsingleton.elim (α := Fin 1) _ _)
    rw [e]
  right_inv _ := rfl

theorem pair_support (w : Cells (pairLabel S).localAt) :
    w ∈ Set.range (pairLabel S).entries ↔ ∃ j, ∀ s, pairAlphabet (pairReader s (w s)) = j := by
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨pairAlphabet (u (0 : Fin 1)),fun s => rfl⟩
  · rintro ⟨j,hj⟩
    refine ⟨fun _ => pairAlphabet.symm j,?_⟩
    funext s
    apply pairReader s |>.injective
    exact (pairAlphabet.symm_apply_eq.mpr (hj s).symm)

theorem binary_cases (w : S → Unit ⊕ Unit) :
    (if ∃ j, ∀ s, w s = j then (1:K) else 0) =
    (if ∀ s, w s = Sum.inl () then 1 else 0) + (if ∀ s, w s = Sum.inr () then 1 else 0) := by
  obtain ⟨s⟩ := ‹Nonempty S›
  by_cases h : ∃ j, ∀ s, w s = j
  · rw [if_pos h]
    obtain ⟨j,hj⟩ := h
    cases j <;> simp [hj]
  · rw [if_neg h,if_neg (fun e => h ⟨_,e⟩),if_neg (fun e => h ⟨_,e⟩),add_zero]

omit [Nonempty S] in
theorem same_tag (w : S → Unit ⊕ Unit) (j : Unit ⊕ Unit) :
    arrayAct (I := fun _ : S => Unit) (J := fun _ => Unit ⊕ Unit)
      (copyMatrix (fun _ _ => j)) (fun _ => (1 : K)) w = if ∀ s, w s = j then 1 else 0 := by
  simp only [arrayAct,Fintype.sum_unique,one_mul]
  split
  next eq =>
    apply prod_eq_one
    intro s _
    exact if_pos (eq s)
  next ne =>
    obtain ⟨s,hs⟩ := not_forall.mp ne
    exact prod_eq_zero (mem_univ s) (if_neg hs)

theorem ArrayPoint.pair_value (φ : ArrayPoint K S) : φ.value (pairLabel S).array = 2 := by
  let U := fun _ : Cells (fun _ : S => Unit) => (1:K)
  have direct := φ.add U U
  have one : φ.value U = 1 := φ.unit
  rw [one,one_add_one_eq_two] at direct
  refine (φ.relabel (fun s => (pairReader s).trans pairAlphabet) _ _ ?_).trans direct
  intro w
  rw [LabelFamily.array]
  let v := fun s => pairAlphabet (pairReader s (w s))
  rw [arraySum,Pi.add_apply]
  have a := congrArg₂ (· + ·) (same_tag (K := K) v (Sum.inl ())) (same_tag v (Sum.inr ()))
  refine Eq.trans ?_ (a.trans (binary_cases v).symm).symm
  by_cases u : w ∈ Set.range (pairLabel S).entries
  · rw [if_pos u,if_pos ((pair_support w).mp u)]
  · rw [if_neg u,if_neg (mt (pair_support w).mpr u)]

theorem PlanarLaws.one_label (laws : PlanarLaws) (H : CompatiblePlane ℂ)
    (P : S ↪ Plane) (p : 0 < placedSemi P) (Y : LabelFamily S) (i : Fin Y.count) :
    H.scale P p * bits ((H.point P p).value (Y.single i).array) = Y.weights P i := by
  have x := laws.label H P Y i
  have nz : (Y.single i).array (K := ℂ) ≠ 0 := by
    rw [← LabelFamily.array_eq]
    exact (EmbeddingLike.map_ne_zero_iff).mpr (Y.single i).tensor_nonzero
  rwa [PlaneValues.evaluate,if_neg nz,dif_pos p,EReal.coe_eq_coe_iff] at x

theorem PlanarLaws.normalization (laws : PlanarLaws) (H : CompatiblePlane ℂ)
    (P : S ↪ Plane) (p : 0 < placedSemi P) : H.scale P p = placedSemi P := by
  have h : H.scale P p * bits ((H.point P p).value (pairLabel S).array) =
      (pairLabel S).weights P (0 : Fin 1) :=
    laws.one_label H P p (pairLabel S) (0 : Fin 1)
  rw [ArrayPoint.pair_value,show bits 2 = 1 by rw [bits,div_self ln2pos.ne'],mul_one] at h
  simpa [LabelFamily.weights,pairLabel,commonLabel,placedSemi] using h

