import ATG.QuadWires

/-! Extract the six total widths and local maps from an unsorted list. -/
namespace ATG
open Finset
open scoped Classical
noncomputable section

variable {N : ℕ} (t : QuadTerm N)

def QuadTerm.read1 (w : t.wireInput.localAt 0) : Triple t.a t.p t.r :=
  (w ⟨(0 : Fin 6),by simp [wireInput]⟩,
   w ⟨(3 : Fin 6),by simp [wireInput]⟩,
   w ⟨(5 : Fin 6),by simp [wireInput]⟩)

theorem QuadTerm.read1_inj : Function.Injective (t.read1) := by
  intro u v e
  funext l
  obtain ⟨i,h⟩ := l
  change Fin 6 at i
  fin_cases i
  · exact congrArg Prod.fst e
  · simp [wireInput] at h
  · simp [wireInput] at h
  · exact congrArg (fun v => v.2.1) e
  · simp [wireInput] at h
  · exact congrArg (fun v => v.2.2) e

def QuadTerm.read2 (w : t.wireInput.localAt 1) : Triple t.a t.b t.q :=
  (w ⟨(0 : Fin 6),by simp [wireInput]⟩,
   w ⟨(1 : Fin 6),by simp [wireInput]⟩,
   w ⟨(4 : Fin 6),by simp [wireInput]⟩)

theorem QuadTerm.read2_inj : Function.Injective (t.read2) := by
  intro u v e
  funext l
  obtain ⟨i,h⟩ := l
  change Fin 6 at i
  fin_cases i
  · exact congrArg Prod.fst e
  · exact congrArg (fun v => v.2.1) e
  · simp [wireInput] at h
  · simp [wireInput] at h
  · exact congrArg (fun v => v.2.2) e
  · simp [wireInput] at h

def QuadTerm.read3 (w : t.wireInput.localAt 2) : Triple t.p t.b t.c :=
  (w ⟨(3 : Fin 6),by simp [wireInput]⟩,
   w ⟨(1 : Fin 6),by simp [wireInput]⟩,
   w ⟨(2 : Fin 6),by simp [wireInput]⟩)

theorem QuadTerm.read3_inj : Function.Injective (t.read3) := by
  intro u v e
  funext l
  obtain ⟨i,h⟩ := l
  change Fin 6 at i
  fin_cases i
  · simp [wireInput] at h
  · exact congrArg (fun v => v.2.1) e
  · exact congrArg (fun v => v.2.2) e
  · exact congrArg Prod.fst e
  · simp [wireInput] at h
  · simp [wireInput] at h

def QuadTerm.read4 (w : t.wireInput.localAt 3) : Triple t.r t.q t.c :=
  (w ⟨(5 : Fin 6),by simp [wireInput]⟩,
   w ⟨(4 : Fin 6),by simp [wireInput]⟩,
   w ⟨(2 : Fin 6),by simp [wireInput]⟩)

theorem QuadTerm.read4_inj : Function.Injective (t.read4) := by
  intro u v e
  funext l
  obtain ⟨i,h⟩ := l
  change Fin 6 at i
  fin_cases i
  · simp [wireInput] at h
  · simp [wireInput] at h
  · exact congrArg (fun v => v.2.2) e
  · simp [wireInput] at h
  · exact congrArg (fun v => v.2.1) e
  · exact congrArg Prod.fst e

def QuadTerm.recover (A : ∀ s, Vec (t.wireInput.localAt s) →ₗ[ℂ] V N) : QuadTerm N where
  a := t.a
  b := t.b
  c := t.c
  p := t.p
  q := t.q
  r := t.r
  pos := t.pos
  maps := ⟨onIndices t.read1 (A 0),onIndices t.read2 (A 1),onIndices t.read3 (A 2),
    onIndices t.read4 (A 3)⟩

theorem QuadTerm.recover_legs (A : ∀ s, Vec (t.wireInput.localAt s) →ₗ[ℂ] V N) :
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
  · exact onIndices_basis t.read4_inj (A 3) w

theorem QuadTerm.recover_output (A : ∀ s, Vec (t.wireInput.localAt s) →ₗ[ℂ] V N) :
    (t.recover A).maps.output = asQuad N (atSites A t.wireInput.tensor) := by
  rw [← QuadTerm.asWire_output,WireTerm.output,QuadTerm.asWire]
  simp only [recover_legs]
  rfl

def emptyQuad (N : ℕ) (Y : LabelFamily (Fin 4)) : QuadTerm N :=
  ⟨Y.widthAt {0,1},Y.widthAt {1,2},Y.widthAt {2,3},Y.widthAt {0,2},Y.widthAt {1,3},Y.widthAt {0,3},
    ⟨Y.width_pos {0,1},Y.width_pos {1,2},Y.width_pos {2,3},Y.width_pos {0,2},Y.width_pos {1,3},Y.width_pos {0,3}⟩,⟨0,0,0,0⟩⟩

def quadBundle (N : ℕ) (Y : LabelFamily (Fin 4)) (w : Y.wires) :
    Bundling Y (emptyQuad N Y).wireInput := by
  apply Bundling.byReaders w
  · change ∀ R : Finset (Fin 4), R.card = 2 →
      ∃ j : Fin 6, ![({0,1} : Finset (Fin 4)),{1,2},{2,3},{0,2},{1,3},{0,3}] j = R
    decide
  · change Function.Injective ![({0,1} : Finset (Fin 4)),{1,2},{2,3},{0,2},{1,3},{0,3}]
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i; change Fin 6 at i; fin_cases i <;> rfl

def toQuadTerm (L : CommonWire 4 N) : QuadTerm N :=
  let g := quadBundle N L.input L.wires
  (emptyQuad N L.input).recover
    (fun s => (L.maps s).comp (renameBasis (g.localIndex s).symm).toLinearMap)

theorem toQuadTerm_output (L : CommonWire 4 N) :
    (toQuadTerm L).maps.output = asQuad N L.output := by
  unfold toQuadTerm
  rw [QuadTerm.recover_output]
  exact congrArg (asQuad N) ((quadBundle N L.input L.wires).forward L.maps)

theorem toQuadTerm_cost (L : CommonWire 4 N) (P : Fin 4 ↪ Plane) :
    (toQuadTerm L).cost (layoutOf P) = L.cost P :=
  ((emptyQuad N L.input).asWire_cost P).symm.trans
    ((quadBundle N L.input L.wires).cost _).symm

