import ATG.ReindexedErrors
import ATG.WireFamily
import ATG.Minimax

/-! A three-wire restriction is a literal term of the arbitrary-site
product model. Reindex each of the three output alphabets locally. -/
namespace ATG
open Finset PiTensorProduct TensorProduct
open scoped Classical
noncomputable section

variable {N : ℕ} (t : Term N)

def Term.wireInput : LabelFamily (Fin 3) where
  count := 3
  d := ![t.x,t.y,t.z]
  pos := by
    intro i
    fin_cases i
    · exact t.pos.1
    · exact t.pos.2.1
    · exact t.pos.2.2
  readers := ![{0,2},{1,2},{0,1}]
  used := by intro i; fin_cases i <;> decide

def fin3family (F : Fin 3 → Type) (x : F 0) (y : F 1) (z : F 2) (i : Fin 3) : F i :=
  Fin.cases x (Fin.cases y (Fin.cases z (fun i => Fin.elim0 i))) i

def Term.wireIndex : (Fin t.x × Fin t.y × Fin t.z) ≃ t.wireInput.Choices where
  toFun w := fin3family (fun i => Fin (t.wireInput.d i)) w.1 w.2.1 w.2.2
  invFun u := (u (0 : Fin 3),u (1 : Fin 3),u (2 : Fin 3))
  left_inv _ := rfl
  right_inv u := by funext i; change Fin 3 at i; fin_cases i <;> rfl

def Term.legBasis (s : Fin 3) : t.wireInput.localAt s → V N := by
  refine fin3family (fun i => t.wireInput.localAt i → V N) ?_ ?_ ?_ s
  · exact fun v => t.maps.A (basisVec (v ⟨(0 : Fin 3),by simp [wireInput]⟩, v ⟨(2 : Fin 3),by simp [wireInput]⟩))
  · exact fun v => t.maps.B (basisVec (v ⟨(2 : Fin 3),by simp [wireInput]⟩, v ⟨(1 : Fin 3),by simp [wireInput]⟩))
  · exact fun v => t.maps.C (basisVec (v ⟨(0 : Fin 3),by simp [wireInput]⟩, v ⟨(1 : Fin 3),by simp [wireInput]⟩))

def Term.legs (s : Fin 3) : Vec (t.wireInput.localAt s) →ₗ[ℂ] V N := fromColumns (t.legBasis s)

def Term.asWire : WireTerm (fun _ : Fin 3 => Fin N) where
  input := t.wireInput
  wires := by intro i; change Fin 3 at i; fin_cases i <;> simp [wireInput]
  maps := t.legs

theorem triangle_semi_placed {a : ℝ} (ha : 0 < a) (hb : a < 1) (h : ℝ) :
    placedSemi (trianglePlacement ha hb h) = Delta a h := by
  rw [placedSemi,trianglePlacement_range,triangle_semi ha hb]
  rfl

theorem Term.asWire_cost {a : ℝ} (ha : 0 < a) (hb : a < 1) (h : ℝ) :
    t.asWire.cost (trianglePlacement ha hb h) = t.cost a h := by
  let P := trianglePlacement ha hb h
  have w (i : Fin 3) (s j : Fin 3) (e : (t.wireInput.readers i : Set (Fin 3)) = {s,j}) :=
    t.wireInput.wire_price P i e
  change (∑ i : Fin 3, t.wireInput.weights P i) = _
  rw [Fin.sum_univ_three,w 0 0 2 (by ext; simp [wireInput]),
      w 1 1 2 (by ext; simp [wireInput]), w 2 0 1 (by ext; simp [wireInput])]
  change length (0,0) (a,h)*B t.x + length (1,0) (a,h)*B t.y +
    length (0,0) (1,0)*B t.z = _
  simp only [cost,cost3,length,sub_zero,sub_self,show a-1 = -(1-a) by ring,side,neg_sq]
  norm_num

theorem siteCoeff_pure {S : Type} [Fintype S] {I : S → Type} [∀ s, Fintype (I s)]
    (x : ∀ s, Vec (I s)) (w : Cells I) :
    siteCoeff I (PiTensorProduct.tprod ℂ x) w = ∏ s, x s (w s) := by
  change (siteBasis I).repr (PiTensorProduct.tprod ℂ x) w = _
  rw [siteBasis,Basis.piTensorProduct_repr_tprod_apply]
  simp

theorem asTriple_pure (u : Fin 3 → V N) :
    asTriple N (PiTensorProduct.tprod ℂ u) = (u 0 ⊗ₜ[ℂ] u 1) ⊗ₜ[ℂ] u 2 := by
  apply coeff3_inj
  funext w
  obtain ⟨i,j,k⟩ := w
  rw [show coeff3 N (asTriple N (PiTensorProduct.tprod ℂ u)) (i,j,k) = _ from
    format_coord (I := fun _ : Fin 3 => Fin N) (cubeCells N) (tripleCoeff N) (PiTensorProduct.tprod ℂ u) (i,j,k)]
  rw [coeff3_pure,siteCoeff_pure,Fin.prod_univ_three]
  rfl

theorem Term.asWire_output : asTriple N t.asWire.output = t.maps.output := by
  change asTriple N (atSites t.legs t.wireInput.tensor) = _
  rw [LabelFamily.expand,← Equiv.sum_comp t.wireIndex,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,map_sum,atSites,PiTensorProduct.map_tprod,asTriple_pure,
    Maps3.output,wires3,TensorProduct.map_tmul]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  have e (s : Fin 3) (w : t.wireInput.localAt s) :
      t.legs s (basisVec w) = t.legBasis s w := columns_basis _ _
  let w := t.wireInput.entries (t.wireIndex (i,j,k))
  exact congrArg₂ (fun u v => u ⊗ₜ[ℂ] v)
    (congrArg₂ (fun u v => u ⊗ₜ[ℂ] v) (e 0 (w 0)) (e 1 (w 1))) (e 2 (w 2))

