import ATG.Frobenius
import ATG.Counterexample

namespace ATG
open TensorProduct Finset
noncomputable section

abbrev Pair (x y : ℕ) := Fin x × Fin y

-- The product of the three wires after grouping the factors at each site.
def wires3 (x y z : ℕ) : Tensor3 (Pair x z) (Pair z y) (Pair x y) :=
  ∑ i : Fin x, ∑ j : Fin y, ∑ k : Fin z,
    (basisVec (i,k) ⊗ₜ[ℂ] basisVec (k,j)) ⊗ₜ[ℂ] basisVec (i,j)

structure Maps3 (N x y z : ℕ) where
  A : Vec (Pair x z) →ₗ[ℂ] V N
  B : Vec (Pair z y) →ₗ[ℂ] V N
  C : Vec (Pair x y) →ₗ[ℂ] V N

variable {m N x y z : ℕ}

def Maps3.output (t : Maps3 N x y z) : Out3 N :=
  TensorProduct.map (TensorProduct.map t.A t.B) t.C (wires3 x y z)

def Maps3.rows (t : Maps3 N x y z) : Tri (Fin N) x y z where
  left a i k := t.A (basisVec (i,k)) a
  right b k j := t.B (basisVec (k,j)) b
  out c i j := t.C (basisVec (i,j)) c

def Tri.maps (t : Tri (Fin N) x y z) : Maps3 N x y z where
  A := fromColumns (fun p a => t.left a p.1 p.2)
  B := fromColumns (fun p a => t.right a p.1 p.2)
  C := fromColumns (fun p a => t.out a p.1 p.2)

theorem Maps3.coeff (t : Maps3 N x y z) : coeff3 N t.output = t.rows.array := by
  funext p
  obtain ⟨a,b,c⟩ := p
  simp only [Maps3.output,wires3,map_sum,map_tmul,Finset.sum_apply,coeff3_pure]
  rfl

theorem Tri.maps_rows (t : Tri (Fin N) x y z) : t.maps.rows = t := by
  cases t
  simp only [Tri.maps,Maps3.rows,columns_basis]

theorem Maps3.sum_coeff {x y z : Fin m → ℕ} (t : ∀ i, Maps3 N (x i) (y i) (z i))
    (p : Cube N) :
    coeff3 N (∑ i, (t i).output) p = ∑ i, (t i).rows.value p.1 p.2.1 p.2.2 := by
  simp only [map_sum,Finset.sum_apply,Maps3.coeff,Tri.array]

-- Literal tensor-product formulation of (5).
theorem tensor_budget {x y z : Fin m → ℕ} (t : ∀ i, Maps3 N (x i) (y i) (z i))
    {T : Cube N → ℤ}
    (integral : ∀ p, coeff3 N (∑ i, (t i).output) p = (T p : ℂ))
    (parity : ∀ p, T p ≡ diagonal3 N p [ZMOD 2]) :
    N ≤ ∑ i, capacity (x i) (y i) (z i) := by
  have e : ModDiag (fun i j k => T (i,j,k)) := fun i j k => parity (i,j,k)
  have h := capacity_budget (fun i => (t i).rows) e
    (fun i j k => (integral (i,j,k)).symm.trans (Maps3.sum_coeff t (i,j,k)))
  simpa using h

theorem tensor_grid_budget {x y z : Fin m → ℕ} (t : ∀ i, Maps3 N (x i) (y i) (z i))
    {b q : ℕ} {ε : ℝ} {noG : Bool} (hq : 1 ≤ q)
    (adm : Meets N b q ε noG (diagonal3 N) (coeff3 N (∑ i, (t i).output))) :
    retain N b ε ≤ ∑ i, capacity (x i) (y i) (z i) := by
  apply projected_budget (fun i => (t i).rows) hq
  rw [show (fun p : Cube N => ∑ i, (t i).rows.value p.1 p.2.1 p.2.2) =
    coeff3 N (∑ i, (t i).output) from (funext (Maps3.sum_coeff t)).symm]
  exact adm

theorem tensor_error_budget {x y z : Fin m → ℕ} (t : ∀ i, Maps3 N (x i) (y i) (z i))
    {b q : ℕ} {ε : ℝ} {noG : Bool} (hq : 1 ≤ q) (he : 0 ≤ ε)
    (adm : Admissible (coeff3 N) (shared3 N) (∑ i, (t i).output) b q ε noG) :
    retain N b ε ≤ ∑ i, capacity (x i) (y i) (z i) :=
  tensor_grid_budget t hq ((admissible_three he _).mp adm)

theorem cost_nonneg {x y z : ℕ} (a h : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    0 ≤ cost3 a h x y z :=
  add_nonneg (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (B_nn hx))
    (mul_nonneg (Real.sqrt_nonneg _) (B_nn hy))) (B_nn hz)

def tensorPrices (a : ℝ) (noG : Bool) : Prices := fun N m b q ε h C =>
  ∃ x y z : Fin m → ℕ, ∃ t : ∀ i, Maps3 N (x i) (y i) (z i),
    (∀ i, 0 < x i ∧ 0 < y i ∧ 0 < z i) ∧
    Meets N b q ε noG (diagonal3 N) (coeff3 N (∑ i, (t i).output)) ∧
    ∀ i, cost3 a h (x i) (y i) (z i) ≤ C

theorem tensor_prices_eq (a : ℝ) (noG : Bool) : tensorPrices a noG = triSet a noG := by
  funext N m b q ε h
  ext C
  constructor
  · rintro ⟨x,y,z,t,hp,hg,hc⟩
    rw [funext (Maps3.sum_coeff t)] at hg
    exact ⟨x,y,z,fun i => (t i).rows,hp,hg,hc⟩
  · rintro ⟨x,y,z,t,hp,hg,hc⟩
    refine ⟨x,y,z,fun i => (t i).maps,hp,?_,hc⟩
    rw [funext (Maps3.sum_coeff (fun i => (t i).maps))]
    simp only [Tri.maps_rows]
    exact hg

theorem tensor_extract {K : ℕ} (hK : 1 ≤ K) :
    ∃ s : ℕ, 0 < s ∧ 2*B s ≤ B K+18*Real.sqrt (B K) ∧
      ∃ t : Maps3 K s s s, t.output = shared3 K := by
  obtain ⟨s,hp,hs,t,h⟩ := extraction hK
  refine ⟨s,hp,hs,t.maps,coeff3_inj K ?_⟩
  rw [Maps3.coeff,Tri.maps_rows]
  funext w
  rw [shared3_coeff]
  obtain ⟨i,j,k⟩ := w
  simp [Tri.array,h i j k,diagonal3,diag3]
