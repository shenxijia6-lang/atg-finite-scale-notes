import ATG.TensorThree

/-! A §1.1–1.2. Each of the three points receives a disjoint pair of
blocks. Merging the two labels separately at each site recovers X + Y. -/
namespace ATG
open TensorProduct Finset
noncomputable section

variable {N : ℕ}

abbrev Double (N : ℕ) := Fin N ⊕ Fin N

def includeBlock (f : Fin N → Double N) : V N →ₗ[ℂ] Vec (Double N) :=
  fromColumns (basisVec ∘ f)

def merge (N : ℕ) : Vec (Double N) →ₗ[ℂ] V N :=
  fromColumns (Sum.elim basisVec basisVec)

def mapAll {I J : Type} (f : Vec I →ₗ[ℂ] Vec J) :
    Tensor3 I I I →ₗ[ℂ] Tensor3 J J J :=
  TensorProduct.map (TensorProduct.map f f) f

def blockSum (X Y : Out3 N) : Tensor3 (Double N) (Double N) (Double N) :=
  mapAll (includeBlock Sum.inl) X + mapAll (includeBlock Sum.inr) Y

theorem merge_left (N : ℕ) :
    (merge N).comp (includeBlock Sum.inl) = LinearMap.id := by
  apply (Pi.basisFun ℂ (Fin N)).ext
  intro i
  change merge N (includeBlock Sum.inl (basisVec i)) = basisVec i
  simp only [merge,includeBlock,columns_basis,Function.comp_apply,Sum.elim_inl]

theorem merge_right (N : ℕ) :
    (merge N).comp (includeBlock Sum.inr) = LinearMap.id := by
  apply (Pi.basisFun ℂ (Fin N)).ext
  intro i
  change merge N (includeBlock Sum.inr (basisVec i)) = basisVec i
  simp only [merge,includeBlock,columns_basis,Function.comp_apply,Sum.elim_inr]

theorem merge_blocks (X Y : Out3 N) : mapAll (merge N) (blockSum X Y) = X+Y := by
  simp only [blockSum,mapAll,map_add,TensorProduct.map_map,← TensorProduct.map_comp,
    merge_left,merge_right,TensorProduct.map_id,LinearMap.id_apply]

/-! Only the ordinary spectral laws used in the specialization are recorded.
They are fields of a parameter. No inhabitant is assumed globally. -/
structure OrdinaryPoint (a h : ℝ) where
  value : ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K], Tensor3 I J K → ℝ
  at_zero : ∀ n, value (0 : Out3 n) = 0
  positive : ∀ {n : ℕ} (X : Out3 n), X ≠ 0 → 0 < value X
  mono : ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {n : ℕ}
    (A : Vec I →ₗ[ℂ] V n) (B : Vec J →ₗ[ℂ] V n) (C : Vec K →ₗ[ℂ] V n)
    (X : Tensor3 I J K), value (TensorProduct.map (TensorProduct.map A B) C X) ≤ value X
  direct : ∀ {n : ℕ} (X Y : Out3 n), value (blockSum X Y) = value X + value Y
  price : ∀ x y z, 0 < x → 0 < y → 0 < z →
    value (wires3 x y z) = (2:ℝ)^(cost3 a h x y z / Delta a h)

structure PlaneSpectrum (a h : ℝ) where
  points : Set (OrdinaryPoint a h)
  inhabited : points.Nonempty

variable {a h : ℝ}

def OrdinaryPoint.val (φ : OrdinaryPoint a h) (Z : Cube N → ℂ) := φ.value (realize Z)

theorem OrdinaryPoint.zero (φ : OrdinaryPoint a h) : φ.val (0 : Cube N → ℂ) = 0 := by
  have e : realize (0 : Cube N → ℂ) = 0 := coeff3_inj N (by rw [realize_coeff,map_zero])
  rw [OrdinaryPoint.val,e,φ.at_zero]

theorem OrdinaryPoint.pos (φ : OrdinaryPoint a h) (Z : Cube N → ℂ) (hz : Z ≠ 0) :
    0 < φ.val Z := by
  apply φ.positive
  intro e
  exact hz ((realize_coeff Z).symm.trans (by rw [e,map_zero]))

theorem OrdinaryPoint.add (φ : OrdinaryPoint a h) (X Y : Cube N → ℂ) :
    φ.val (X+Y) ≤ φ.val X + φ.val Y := by
  have e : realize (X+Y) = realize X + realize Y := coeff3_inj N
    (by rw [realize_coeff,map_add,realize_coeff,realize_coeff])
  unfold OrdinaryPoint.val
  rw [e,← merge_blocks,← φ.direct]
  exact φ.mono (merge N) (merge N) (merge N) _

theorem OrdinaryPoint.wire (φ : OrdinaryPoint a h) {x y z : ℕ} (t : Tri (Fin N) x y z)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    φ.val t.array ≤ (2:ℝ)^(cost3 a h x y z / Delta a h) := by
  have e : realize t.array = t.maps.output := coeff3_inj N
    (by rw [realize_coeff,Maps3.coeff,Tri.maps_rows])
  rw [OrdinaryPoint.val,e,← φ.price x y z hx hy hz]
  exact φ.mono t.maps.A t.maps.B t.maps.C _
