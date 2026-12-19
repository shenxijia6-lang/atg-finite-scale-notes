import ATG.WireTriple

/-! Six merged edges are precisely a list of six shared labels.
The local functions receive all three incident labels jointly. -/
namespace ATG
open Finset TensorProduct
open scoped Classical
noncomputable section

structure QuadTerm (N : ℕ) where
  a : ℕ
  b : ℕ
  c : ℕ
  p : ℕ
  q : ℕ
  r : ℕ
  pos : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < p ∧ 0 < q ∧ 0 < r
  maps : Maps4 N a b c p q r

variable {N : ℕ} (t : QuadTerm N)

def layoutOf (P : Fin 4 ↪ Plane) : Layout := (P 0,P 1,P 2,P 3)

def QuadTerm.cost (p : Layout) :=
  cost4 (d12 p) (d23 p) (d34 p) (d13 p) (d24 p) (d14 p) t.a t.b t.c t.p t.q t.r

def QuadTerm.wireInput : LabelFamily (Fin 4) where
  count := 6
  d := ![t.a,t.b,t.c,t.p,t.q,t.r]
  pos := by
    intro i
    fin_cases i
    · exact t.pos.1
    · exact t.pos.2.1
    · exact t.pos.2.2.1
    · exact t.pos.2.2.2.1
    · exact t.pos.2.2.2.2.1
    · exact t.pos.2.2.2.2.2
  readers := ![{0,1},{1,2},{2,3},{0,2},{1,3},{0,3}]
  used := by intro i; fin_cases i <;> decide

def fin4family (F : Fin 4 → Type) (a : F 0) (b : F 1) (c : F 2) (d : F 3) (i : Fin 4) : F i :=
  Fin.cases a (fin3family (fun j => F j.succ) b c d) i

def fin6family (F : Fin 6 → Type) (a : F 0) (b : F 1) (c : F 2) (d : F 3) (e : F 4) (f : F 5)
    (i : Fin 6) : F i :=
  Fin.cases a (Fin.cases b (fin4family (fun j => F j.succ.succ) c d e f)) i

def QuadTerm.wireIndex :
    (Fin t.a × Fin t.b × Fin t.q × Fin t.p × Fin t.r × Fin t.c) ≃ t.wireInput.Choices where
  toFun w := fin6family (fun i => Fin (t.wireInput.d i))
    w.1 w.2.1 w.2.2.2.2.2 w.2.2.2.1 w.2.2.1 w.2.2.2.2.1
  invFun u := (u (0 : Fin 6),u (1 : Fin 6),u (4 : Fin 6),u (3 : Fin 6),u (5 : Fin 6),u (2 : Fin 6))
  left_inv _ := rfl
  right_inv u := by funext i; change Fin 6 at i; fin_cases i <;> rfl

def QuadTerm.legBasis (s : Fin 4) : t.wireInput.localAt s → V N := by
  refine fin4family (fun i => t.wireInput.localAt i → V N) ?_ ?_ ?_ ?_ s
  · exact fun v => t.maps.A (basisVec
      (v ⟨(0 : Fin 6),by simp [wireInput]⟩,v ⟨(3 : Fin 6),by simp [wireInput]⟩,v ⟨(5 : Fin 6),by simp [wireInput]⟩))
  · exact fun v => t.maps.B (basisVec
      (v ⟨(0 : Fin 6),by simp [wireInput]⟩,v ⟨(1 : Fin 6),by simp [wireInput]⟩,v ⟨(4 : Fin 6),by simp [wireInput]⟩))
  · exact fun v => t.maps.C (basisVec
      (v ⟨(3 : Fin 6),by simp [wireInput]⟩,v ⟨(1 : Fin 6),by simp [wireInput]⟩,v ⟨(2 : Fin 6),by simp [wireInput]⟩))
  · exact fun v => t.maps.D (basisVec
      (v ⟨(5 : Fin 6),by simp [wireInput]⟩,v ⟨(4 : Fin 6),by simp [wireInput]⟩,v ⟨(2 : Fin 6),by simp [wireInput]⟩))

def QuadTerm.legs (s : Fin 4) : Vec (t.wireInput.localAt s) →ₗ[ℂ] V N := fromColumns (t.legBasis s)

def QuadTerm.asWire : CommonWire 4 N where
  input := t.wireInput
  wires := by intro i; change Fin 6 at i; fin_cases i <;> simp [wireInput]
  maps := t.legs

theorem asQuad_pure (u : Fin 4 → V N) :
    asQuad N (PiTensorProduct.tprod ℂ u) =
      ((u 0 ⊗ₜ[ℂ] u 1) ⊗ₜ[ℂ] u 2) ⊗ₜ[ℂ] u 3 := by
  apply coeff4_inj
  funext w
  obtain ⟨i,j,k,l⟩ := w
  rw [show coeff4 N (asQuad N (PiTensorProduct.tprod ℂ u)) (i,j,k,l) = _ from
    format_coord (I := fun _ : Fin 4 => Fin N) (hyperCells N) (quadCoeff N)
      (PiTensorProduct.tprod ℂ u) (i,j,k,l)]
  rw [coeff4_pure,siteCoeff_pure,Fin.prod_univ_four]
  rfl

theorem QuadTerm.asWire_output : asQuad N t.asWire.output = t.maps.output := by
  change asQuad N (atSites t.legs t.wireInput.tensor) = _
  rw [LabelFamily.expand,← Equiv.sum_comp t.wireIndex,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,map_sum,atSites,PiTensorProduct.map_tprod,asQuad_pure,
    Maps4.output,wires4,TensorProduct.map_tmul]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro k _
  have e (s : Fin 4) (w : t.wireInput.localAt s) :
      t.legs s (basisVec w) = t.legBasis s w := columns_basis _ _
  let w := t.wireInput.entries (t.wireIndex (i,j,l,d,m,k))
  exact congrArg₂ (fun u v => u ⊗ₜ[ℂ] v)
    (congrArg₂ (fun u v => u ⊗ₜ[ℂ] v)
      (congrArg₂ (fun u v => u ⊗ₜ[ℂ] v) (e 0 (w 0)) (e 1 (w 1))) (e 2 (w 2))) (e 3 (w 3))

theorem QuadTerm.asWire_cost (P : Fin 4 ↪ Plane) :
    t.asWire.cost P = t.cost (layoutOf P) := by
  have w (i : Fin 6) (s j : Fin 4) (e : (t.wireInput.readers i : Set (Fin 4)) = {s,j}) :=
    t.wireInput.wire_price P i e
  change (∑ i : Fin 6, t.wireInput.weights P i) = _
  rw [show (∑ i : Fin 6, t.wireInput.weights P i) =
      t.wireInput.weights P (0 : Fin 6) +
      t.wireInput.weights P (1 : Fin 6) +
      t.wireInput.weights P (2 : Fin 6) +
      t.wireInput.weights P (3 : Fin 6) +
      t.wireInput.weights P (4 : Fin 6) +
      t.wireInput.weights P (5 : Fin 6) by
        simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
        simp [add_assoc],
      w 0 0 1 (by ext; simp [wireInput]),
      w 1 1 2 (by ext; simp [wireInput]),
      w 2 2 3 (by ext; simp [wireInput]),
      w 3 0 2 (by ext; simp [wireInput]),
      w 4 1 3 (by ext; simp [wireInput]),
      w 5 0 3 (by ext; simp [wireInput])]
  rfl

