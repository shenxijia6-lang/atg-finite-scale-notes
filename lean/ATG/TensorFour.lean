import ATG.Frobenius
import ATG.QuadModel

namespace ATG
open TensorProduct Finset
noncomputable section

abbrev Triple (x y z : ℕ) := Fin x × Fin y × Fin z

def wires4 (a b c p q r : ℕ) :
    Tensor4 (Triple a p r) (Triple a b q) (Triple p b c) (Triple r q c) :=
  ∑ i : Fin a, ∑ j : Fin b, ∑ l : Fin q, ∑ d : Fin p, ∑ m : Fin r, ∑ k : Fin c,
    ((basisVec (i,d,m) ⊗ₜ[ℂ] basisVec (i,j,l)) ⊗ₜ[ℂ] basisVec (d,j,k)) ⊗ₜ[ℂ] basisVec (m,l,k)

structure Maps4 (N a b c p q r : ℕ) where
  A : Vec (Triple a p r) →ₗ[ℂ] V N
  B : Vec (Triple a b q) →ₗ[ℂ] V N
  C : Vec (Triple p b c) →ₗ[ℂ] V N
  D : Vec (Triple r q c) →ₗ[ℂ] V N

variable {N a b c p q r : ℕ}

def Maps4.output (t : Maps4 N a b c p q r) : Out4 N :=
  TensorProduct.map (TensorProduct.map (TensorProduct.map t.A t.B) t.C) t.D (wires4 a b c p q r)

def Maps4.rows (t : Maps4 N a b c p q r) : Quad (Fin N) a b c p q r where
  one A i d m := t.A (basisVec (i,d,m)) A
  two B i j l := t.B (basisVec (i,j,l)) B
  three C d j k := t.C (basisVec (d,j,k)) C
  four D m l k := t.D (basisVec (m,l,k)) D

def Quad.maps (t : Quad (Fin N) a b c p q r) : Maps4 N a b c p q r where
  A := fromColumns (fun w A => t.one A w.1 w.2.1 w.2.2)
  B := fromColumns (fun w B => t.two B w.1 w.2.1 w.2.2)
  C := fromColumns (fun w C => t.three C w.1 w.2.1 w.2.2)
  D := fromColumns (fun w D => t.four D w.1 w.2.1 w.2.2)

theorem Maps4.coeff (t : Maps4 N a b c p q r) : coeff4 N t.output = t.rows.array := by
  funext w
  obtain ⟨A,B,C,D⟩ := w
  simp only [Maps4.output,wires4,map_sum,map_tmul,Finset.sum_apply,coeff4_pure]
  rfl

theorem Quad.maps_rows (t : Quad (Fin N) a b c p q r) : t.maps.rows = t := by
  cases t
  simp only [Quad.maps,Maps4.rows,columns_basis]

def tensorPrices4 (d e f i j k : ℝ) (noG : Bool) (N Q : ℕ) (ε : ℝ) : Set ℝ :=
  {C | ∃ a b c p q r : ℕ, ∃ t : Maps4 N a b c p q r,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < p ∧ 0 < q ∧ 0 < r ∧
    Admissible (coeff4 N) (shared4 N) t.output 0 Q ε noG ∧ cost4 d e f i j k a b c p q r = C}

theorem tensor_prices4_eq (d e f i j k : ℝ) (noG : Bool) (N Q : ℕ) {ε : ℝ}
    (he : 0 ≤ ε) :
    tensorPrices4 d e f i j k noG N Q ε = quadSet d e f i j k noG N Q ε := by
  ext X
  constructor
  · rintro ⟨a,b,c,p,q,r,t,ha,hb,hc,hp,hq,hr,hg,eq⟩
    rw [admissible_four he,Maps4.coeff] at hg
    exact ⟨a,b,c,p,q,r,t.rows,ha,hb,hc,hp,hq,hr,hg,eq⟩
  · rintro ⟨a,b,c,p,q,r,t,ha,hb,hc,hp,hq,hr,hg,eq⟩
    refine ⟨a,b,c,p,q,r,t.maps,ha,hb,hc,hp,hq,hr,?_,eq⟩
    rw [admissible_four he,Maps4.coeff,Quad.maps_rows]
    exact hg

theorem tensor_four_budget {Q : ℕ} {ε : ℝ} {noG : Bool} (t : Maps4 N a b c p q r)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hn : 1 ≤ N) (hQ : 1 ≤ Q) (he : 0 ≤ ε) (hs : ε < 1)
    (h : Admissible (coeff4 N) (shared4 N) t.output 0 Q ε noG) :
    Four (retain N 0 ε) a b c p q r := by
  rw [admissible_four he,Maps4.coeff] at h
  exact projected_four t.rows ha hb hc hp hq hr hQ (omitted he hs hn).1 h
