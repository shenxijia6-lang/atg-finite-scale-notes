import ATG.TensorThree

/-! Literal maximum over the used terms. Varying the number of terms
from one through m gives exactly the same optimum as padding with zeros. -/
namespace ATG
open Finset
noncomputable section

structure Term (N : ℕ) where
  x : ℕ
  y : ℕ
  z : ℕ
  pos : 0 < x ∧ 0 < y ∧ 0 < z
  maps : Maps3 N x y z

variable {N m k b q : ℕ} {a h ε : ℝ} {noG : Bool}

def Term.cost (t : Term N) (a h : ℝ) := cost3 a h t.x t.y t.z

def unused (N : ℕ) : Term N :=
  ⟨1,1,1,by decide,⟨0,0,0⟩⟩

theorem unused_output (N : ℕ) : (unused N).maps.output = 0 := by
  unfold unused Maps3.output
  simp only [wires3,map_sum,TensorProduct.map_tmul, LinearMap.zero_apply,TensorProduct.zero_tmul,sum_const_zero]

def pad (m : ℕ) (t : Fin k → Term N) (i : Fin m) : Term N :=
  if h : i.val < k then t ⟨i.val,h⟩ else unused N

theorem pad_sum (t : Fin k → Term N) (hk : k ≤ m) :
    (∑ i, (pad m t i).maps.output) = ∑ i, (t i).maps.output := by
  let f := Fin.castLEEmb hk
  rw [← sum_subset (subset_univ (univ.map f)),sum_map]
  · apply sum_congr rfl
    intro i _
    rw [pad,dif_pos (show (f i).val < k from i.isLt)]; rfl
  · intro i _ hi
    have h : ¬ i.val < k := fun h => hi (mem_map.mpr ⟨⟨i.val,h⟩,mem_univ _,rfl⟩)
    rw [pad,dif_neg h,unused_output]

def actualPrices (a : ℝ) (noG : Bool) : Prices := fun N m b q ε h C =>
  ∃ k, k ≤ m ∧ ∃ t : Fin k → Term N,
    Admissible (coeff3 N) (shared3 N) (∑ i, (t i).maps.output) b q ε noG ∧
    IsGreatest (Set.range (fun i => (t i).cost a h)) C

theorem max_to_ceiling {C : ℝ} (he : 0 ≤ ε) (hc : C ∈ actualPrices a noG N m b q ε h) :
    C ∈ tensorPrices a noG N m b q ε h := by
  obtain ⟨k,hk,t,hg,hm⟩ := hc
  refine ⟨fun i => (pad m t i).x, fun i => (pad m t i).y, fun i => (pad m t i).z,
    fun i => (pad m t i).maps, fun i => (pad m t i).pos,?_,?_⟩
  · rw [pad_sum t hk]; exact (admissible_three he _).mp hg
  · intro i
    change (pad m t i).cost a h ≤ C
    unfold pad
    split
    next h => exact hm.2 ⟨⟨i.val,h⟩,rfl⟩
    next =>
      obtain ⟨j,rfl⟩ := hm.1
      simp only [unused,Term.cost,cost3,B_one,mul_zero,add_zero]
      exact cost_nonneg a h (t j).pos.1 (t j).pos.2.1 (t j).pos.2.2

theorem tensor_minimax (ha : 0 < a) (hb : a < 1) (hn : 0 < N) (hm : 0 < m)
    (he : 0 ≤ ε) (hs : ε < 1) (h : ℝ) :
    IsLeast (actualPrices a noG N m b q ε h) (triMin a noG N m b q ε h) := by
  have opt := tri_attained (b := b) (q := q) (noG := noG) ha hb hn hm he hs h
  rw [← tensor_prices_eq] at opt
  refine ⟨?_,fun _ hC => opt.2 (max_to_ceiling he hC)⟩
  obtain ⟨x,y,z,t,pos,hg,price⟩ := opt.1
  let w := fun i => (⟨x i,y i,z i,pos i,t i⟩ : Term N)
  refine ⟨m,le_rfl,w,(admissible_three he _).mpr hg,?_,?_⟩
  · haveI : NeZero m := ⟨hm.ne'⟩
    obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => (w j).cost a h) univ_nonempty
    exact ⟨i,le_antisymm (price i) (opt.2 ⟨x,y,z,t,pos,hg,fun j => hi j (mem_univ _)⟩)⟩
  · rintro _ ⟨j,rfl⟩
    exact price j

def F3 (a : ℝ) (noG : Bool) (N m b q : ℕ) (ε h : ℝ) :=
  sInf (actualPrices a noG N m b q ε h)

theorem F3_eq (ha : 0 < a) (hb : a < 1) (hn : 0 < N) (hm : 0 < m)
    (he : 0 ≤ ε) (hs : ε < 1) (h : ℝ) :
    F3 a noG N m b q ε h = triMin a noG N m b q ε h :=
  (tensor_minimax ha hb hn hm he hs h).csInf_eq

theorem F3_min (ha : 0 < a) (hb : a < 1) (hn : 0 < N) (hm : 0 < m)
    (he : 0 ≤ ε) (hs : ε < 1) (h : ℝ) :
    IsLeast (actualPrices a noG N m b q ε h) (F3 a noG N m b q ε h) := by
  rw [F3_eq ha hb hn hm he hs]
  exact tensor_minimax ha hb hn hm he hs h

theorem exact_three (Z : Out3 N) :
    Admissible (coeff3 N) (shared3 N) Z b q 0 true ↔ Z = shared3 N :=
  no_errors (coeff3_inj N) (shared3_coeff N)
