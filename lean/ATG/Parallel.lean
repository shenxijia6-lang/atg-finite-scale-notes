import ATG.Labels

/-! Combining parallel lines at the level of arbitrary local maps. An
empty family has a single label and contributes zero to the cost. -/
namespace ATG
open TensorProduct Finset
noncomputable section

structure Lines where
  count : ℕ
  width : Fin count → ℕ
  pos : ∀ i, 0 < width i

abbrev Lines.Label (L : Lines) := ∀ i, Fin (L.width i)
def Lines.total (L : Lines) := ∏ i, L.width i
def Lines.price (L : Lines) (d : ℝ) := ∑ i, d * B (L.width i)
def Lines.pack (L : Lines) : L.Label ≃ Fin L.total := coalesce L.width

theorem Lines.positive (L : Lines) : 0 < L.total :=
  Finset.prod_pos fun i _ => L.pos i

theorem Lines.price_eq (L : Lines) (d : ℝ) : L.price d = d * B L.total :=
  parallel_cost L.width L.pos d

theorem Lines.sum_pack (L : Lines) {V : Type} [AddCommMonoid V] (f : Fin L.total → V) :
    ∑ i, f i = ∑ x, f (L.pack x) := (Equiv.sum_comp L.pack f).symm

structure Parallel3 (N : ℕ) (X Y Z : Lines) where
  A : Vec (X.Label × Z.Label) →ₗ[ℂ] V N
  B : Vec (Z.Label × Y.Label) →ₗ[ℂ] V N
  C : Vec (X.Label × Y.Label) →ₗ[ℂ] V N

variable {N : ℕ} {X Y Z : Lines}

def Parallel3.output (t : Parallel3 N X Y Z) : Out3 N :=
  ∑ i, ∑ j, ∑ k,
    (t.A (basisVec (i,k)) ⊗ₜ[ℂ] t.B (basisVec (k,j))) ⊗ₜ[ℂ] t.C (basisVec (i,j))

def Parallel3.group (t : Parallel3 N X Y Z) : Maps3 N X.total Y.total Z.total where
  A := fromColumns fun p => t.A (basisVec (X.pack.symm p.1,Z.pack.symm p.2))
  B := fromColumns fun p => t.B (basisVec (Z.pack.symm p.1,Y.pack.symm p.2))
  C := fromColumns fun p => t.C (basisVec (X.pack.symm p.1,Y.pack.symm p.2))

theorem Parallel3.group_output (t : Parallel3 N X Y Z) : t.group.output = t.output := by
  simp only [Parallel3.output,group,Maps3.output,wires3,map_sum,TensorProduct.map_tmul,
    columns_basis,Lines.sum_pack,Equiv.symm_apply_apply]

theorem Parallel3.expand (t : Maps3 N X.total Y.total Z.total) :
    ∃ s : Parallel3 N X Y Z, s.output = t.output := by
  let s : Parallel3 N X Y Z :=
    ⟨fromColumns fun p => t.A (basisVec (X.pack p.1,Z.pack p.2)),
      fromColumns fun p => t.B (basisVec (Z.pack p.1,Y.pack p.2)),
      fromColumns fun p => t.C (basisVec (X.pack p.1,Y.pack p.2))⟩
  refine ⟨s,?_⟩
  simp only [Parallel3.output,s,Maps3.output,wires3,map_sum,TensorProduct.map_tmul,
    columns_basis,Lines.sum_pack]

theorem parallel_price3 (X Y Z : Lines) (a h : ℝ) :
    X.price (side a h) + Y.price (side (1-a) h) + Z.price 1 =
      cost3 a h X.total Y.total Z.total := by simp [Lines.price_eq,cost3]

theorem parallel_budget {m b q : ℕ} {ε : ℝ} {noG : Bool}
    {X Y Z : Fin m → Lines} (t : ∀ i, Parallel3 N (X i) (Y i) (Z i))
    (hq : 1 ≤ q) (he : 0 ≤ ε)
    (adm : Admissible (coeff3 N) (shared3 N) (∑ i, (t i).output) b q ε noG) :
    retain N b ε ≤ ∑ i, capacity (X i).total (Y i).total (Z i).total := by
  apply tensor_error_budget (ε := ε) (b := b) (noG := noG)
    (fun i => (t i).group) hq he
  simp only [Parallel3.group_output]
  exact adm

structure Parallel4 (N : ℕ) (L M D X Y Z : Lines) where
  A : Vec (L.Label × X.Label × Z.Label) →ₗ[ℂ] V N
  B : Vec (L.Label × M.Label × Y.Label) →ₗ[ℂ] V N
  C : Vec (X.Label × M.Label × D.Label) →ₗ[ℂ] V N
  E : Vec (Z.Label × Y.Label × D.Label) →ₗ[ℂ] V N

variable {L M D : Lines}

def Parallel4.output (t : Parallel4 N L M D X Y Z) : Out4 N :=
  ∑ i, ∑ j, ∑ l, ∑ d, ∑ m, ∑ k,
    ((t.A (basisVec (i,d,m)) ⊗ₜ[ℂ] t.B (basisVec (i,j,l))) ⊗ₜ[ℂ]
      t.C (basisVec (d,j,k))) ⊗ₜ[ℂ] t.E (basisVec (m,l,k))

def Parallel4.group (t : Parallel4 N L M D X Y Z) :
    Maps4 N L.total M.total D.total X.total Y.total Z.total where
  A := fromColumns fun p =>
    t.A (basisVec (L.pack.symm p.1,X.pack.symm p.2.1,Z.pack.symm p.2.2))
  B := fromColumns fun p =>
    t.B (basisVec (L.pack.symm p.1,M.pack.symm p.2.1,Y.pack.symm p.2.2))
  C := fromColumns fun p =>
    t.C (basisVec (X.pack.symm p.1,M.pack.symm p.2.1,D.pack.symm p.2.2))
  D := fromColumns fun p =>
    t.E (basisVec (Z.pack.symm p.1,Y.pack.symm p.2.1,D.pack.symm p.2.2))

theorem Parallel4.group_output (t : Parallel4 N L M D X Y Z) : t.group.output = t.output := by
  simp only [Parallel4.output,group,Maps4.output,wires4,map_sum,TensorProduct.map_tmul,
    columns_basis,Lines.sum_pack,Equiv.symm_apply_apply]

theorem Parallel4.expand (t : Maps4 N L.total M.total D.total X.total Y.total Z.total) :
    ∃ s : Parallel4 N L M D X Y Z, s.output = t.output := by
  let s : Parallel4 N L M D X Y Z :=
    ⟨fromColumns fun p => t.A (basisVec (L.pack p.1,X.pack p.2.1,Z.pack p.2.2)),
      fromColumns fun p => t.B (basisVec (L.pack p.1,M.pack p.2.1,Y.pack p.2.2)),
      fromColumns fun p => t.C (basisVec (X.pack p.1,M.pack p.2.1,D.pack p.2.2)),
      fromColumns fun p => t.D (basisVec (Z.pack p.1,Y.pack p.2.1,D.pack p.2.2))⟩
  refine ⟨s,?_⟩
  simp only [Parallel4.output,s,Maps4.output,wires4,map_sum,TensorProduct.map_tmul,
    columns_basis,Lines.sum_pack]

theorem parallel_price4 (L M D X Y Z : Lines) (d e f i j k : ℝ) :
    L.price d + M.price e + D.price f + X.price i + Y.price j + Z.price k =
      cost4 d e f i j k L.total M.total D.total X.total Y.total Z.total := by
  simp [Lines.price_eq,cost4]

theorem parallel_four_budget {q : ℕ} {ε : ℝ} {noG : Bool} (t : Parallel4 N L M D X Y Z)
    (hn : 1 ≤ N) (hq : 1 ≤ q) (he : 0 ≤ ε) (hs : ε < 1)
    (adm : Admissible (coeff4 N) (shared4 N) t.output 0 q ε noG) :
    Four (retain N 0 ε) L.total M.total D.total X.total Y.total Z.total := by
  apply tensor_four_budget (q := Y.total) (noG := noG) t.group L.positive M.positive D.positive
    X.positive Y.positive Z.positive hn hq he hs
  exact t.group_output.symm ▸ adm
