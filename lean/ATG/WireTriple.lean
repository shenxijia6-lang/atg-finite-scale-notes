import ATG.BundleLabels

/-! From an arbitrary finite list of wires with two readers each to a
three-edge restriction. The recovered local columns are unrestricted. -/
namespace ATG
open Finset
open scoped Classical
noncomputable section

variable {N : ℕ} (t : Term N)

def Term.read1 (w : t.wireInput.localAt 0) : Pair t.x t.z :=
  (w ⟨(0 : Fin 3),by simp [wireInput]⟩,
   w ⟨(2 : Fin 3),by simp [wireInput]⟩)

theorem Term.read1_inj : Function.Injective (t.read1) := by
  intro u v e
  funext l
  obtain ⟨i,h⟩ := l
  change Fin 3 at i
  fin_cases i
  · exact congrArg Prod.fst e
  · simp [wireInput] at h
  · exact congrArg Prod.snd e

def Term.read2 (w : t.wireInput.localAt 1) : Pair t.z t.y :=
  (w ⟨(2 : Fin 3),by simp [wireInput]⟩,
   w ⟨(1 : Fin 3),by simp [wireInput]⟩)

theorem Term.read2_inj : Function.Injective (t.read2) := by
  intro u v e
  funext l
  obtain ⟨i,h⟩ := l
  change Fin 3 at i
  fin_cases i
  · simp [wireInput] at h
  · exact congrArg Prod.snd e
  · exact congrArg Prod.fst e

def Term.read3 (w : t.wireInput.localAt 2) : Pair t.x t.y :=
  (w ⟨(0 : Fin 3),by simp [wireInput]⟩,
   w ⟨(1 : Fin 3),by simp [wireInput]⟩)

theorem Term.read3_inj : Function.Injective (t.read3) := by
  intro u v e
  funext l
  obtain ⟨i,h⟩ := l
  change Fin 3 at i
  fin_cases i
  · exact congrArg Prod.fst e
  · exact congrArg Prod.snd e
  · simp [wireInput] at h

def Term.recover (A : ∀ s, Vec (t.wireInput.localAt s) →ₗ[ℂ] V N) : Term N where
  x := t.x
  y := t.y
  z := t.z
  pos := t.pos
  maps := ⟨onIndices t.read1 (A 0),onIndices t.read2 (A 1),onIndices t.read3 (A 2)⟩

theorem Term.recover_legs (A : ∀ s, Vec (t.wireInput.localAt s) →ₗ[ℂ] V N) :
    (t.recover A).legs = A := by
  funext s
  apply (Pi.basisFun ℂ _).ext
  intro w
  have e := columns_basis ((t.recover A).legBasis s) w
  apply e.trans
  fin_cases s
  · exact onIndices_basis t.read1_inj (A 0) w
  · exact onIndices_basis t.read2_inj (A 1) w
  · exact onIndices_basis t.read3_inj (A 2) w

theorem Term.recover_output (A : ∀ s, Vec (t.wireInput.localAt s) →ₗ[ℂ] V N) :
    (t.recover A).maps.output = asTriple N (atSites A t.wireInput.tensor) := by
  rw [← Term.asWire_output,WireTerm.output,Term.asWire]
  simp only [recover_legs]
  rfl

def emptyTriple (N : ℕ) (Y : LabelFamily (Fin 3)) : Term N :=
  ⟨Y.widthAt {0,2},Y.widthAt {1,2},Y.widthAt {0,1},
    ⟨Y.width_pos _,Y.width_pos _,Y.width_pos _⟩,⟨0,0,0⟩⟩

def tripleBundle (N : ℕ) (Y : LabelFamily (Fin 3)) (w : Y.wires) :
    Bundling Y (emptyTriple N Y).wireInput := by
  apply Bundling.byReaders w
  · change ∀ R : Finset (Fin 3), R.card = 2 →
      ∃ j : Fin 3, (![({0,2} : Finset (Fin 3)),{1,2},{0,1}] j) = R
    decide
  · change Function.Injective ![({0,2} : Finset (Fin 3)),{1,2},{0,1}]
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i; change Fin 3 at i; fin_cases i <;> rfl

abbrev CommonWire (s N : ℕ) := WireTerm (fun _ : Fin s => Fin N)

def toTerm (L : CommonWire 3 N) : Term N :=
  let g := tripleBundle N L.input L.wires
  (emptyTriple N L.input).recover
    (fun s => (L.maps s).comp (renameBasis (g.localIndex s).symm).toLinearMap)

theorem toTerm_output (L : CommonWire 3 N) :
    (toTerm L).maps.output = asTriple N L.output := by
  unfold toTerm
  rw [Term.recover_output]
  exact congrArg (asTriple N) ((tripleBundle N L.input L.wires).forward L.maps)

theorem toTerm_cost (L : CommonWire 3 N) {a : ℝ} (ha : 0 < a) (hb : a < 1) (h : ℝ) :
    (toTerm L).cost a h = L.cost (trianglePlacement ha hb h) :=
  ((emptyTriple N L.input).asWire_cost ha hb h).symm.trans
    ((tripleBundle N L.input L.wires).cost _).symm

