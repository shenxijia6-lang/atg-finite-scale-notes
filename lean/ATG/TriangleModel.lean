import ATG.Truncate

/-! Cost ceilings for at most m terms. A zero summand of dimensions
1,1,1 can be used for unused positions. -/
namespace ATG
open Finset
noncomputable section

def triSet (a : ℝ) (noG : Bool) : Prices := fun N m b q ε h C =>
  ∃ x y z : Fin m → ℕ, ∃ t : ∀ i, Tri (Fin N) (x i) (y i) (z i),
    (∀ i, 0 < x i ∧ 0 < y i ∧ 0 < z i) ∧
    Meets N b q ε noG (diagonal3 N) (fun p => ∑ i, (t i).value p.1 p.2.1 p.2.2) ∧
    ∀ i, cost3 a h (x i) (y i) (z i) ≤ C

variable {N m b q R K x y z : ℕ} {a h ε C : ℝ} {noG : Bool}

theorem tri_terms (hq : 1 ≤ q) (hf : C ∈ triSet a noG N m b q ε h) :
    Nonempty (Terms (retain N b ε) m a h C) := by
  obtain ⟨x,y,z,t,hp,adm,prices⟩ := hf
  exact ⟨⟨x,y,z,fun i => capacity (x i) (y i) (z i), hp,
    fun _ _ l r => capacity_test l r, projected_budget t hq adm, prices⟩⟩

def ExactBlock (t : Tri (Fin K) x y z) : Prop :=
  ∀ i j k, t.value i j k = if i = k ∧ j = k then 1 else 0

def tree (K : ℕ) : Tri (Fin K) K K 1 where
  left i a _ := endpoint i a
  right j _ b := endpoint j b
  out := middle

theorem exact_tree (K : ℕ) : ExactBlock (tree K) := by
  intro i j k
  simpa [tree, Tri.value] using tree3 i j k

def Tri.gate (t : Tri (Fin K) x y z) (f : Fin N → Fin m × Fin K) (R : ℕ)
    (s : Fin m) : Tri (Fin N) x y z where
  left i := if i.val < R ∧ (f i).1 = s then t.left (f i).2 else 0
  right i := if i.val < R ∧ (f i).1 = s then t.right (f i).2 else 0
  out i := if i.val < R ∧ (f i).1 = s then t.out (f i).2 else 0

theorem gate_value {t : Tri (Fin K) x y z} (et : ExactBlock t)
    {f : Fin N → Fin m × Fin K}
    (inj : ∀ i j : Fin N, i.val < R → j.val < R → (f i = f j ↔ i = j))
    (s : Fin m) (i j k : Fin N) :
    (t.gate f R s).value i j k =
      if (f i).1 = s then (if i.val < R ∧ i = k ∧ j = k then 1 else 0) else 0 := by
  by_cases hi : i.val < R ∧ (f i).1 = s
  · by_cases hj : j.val < R ∧ (f j).1 = s
    · by_cases hk : k.val < R ∧ (f k).1 = s
      · simp only [Tri.gate, Tri.value,if_pos hi,if_pos hj,if_pos hk]
        change t.value (f i).2 (f j).2 (f k).2 = _
        rw [et, if_pos hi.2]
        have ik := inj i k hi.1 hk.1
        have jk := inj j k hj.1 hk.1
        simp only [Prod.ext_iff,hi.2,hj.2,hk.2, true_and] at ik jk
        simp only [ik, jk, hi.1, true_and]
      · have hn : i ≠ k := by rintro rfl; contradiction
        simp [Tri.gate,Tri.value,hk,hn]
    · have hn : ¬ (i = k ∧ j = k) := by rintro ⟨rfl,rfl⟩; contradiction
      simp [Tri.gate,Tri.value,hj,hn]
  · simp only [Tri.gate,Tri.value,if_neg hi,Pi.zero_apply,zero_mul,sum_const_zero]
    split <;> simp_all

theorem block_price (hn : 0 < N) (hm : 0 < m) (he : 0 ≤ ε) (hs : ε < 1)
    {t : Tri (Fin (block (retain N 0 ε) m)) x y z} (et : ExactBlock t)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    cost3 a h x y z ∈ triSet a noG N m b q ε h := by
  obtain ⟨f,inj⟩ := label_code N (omitted he hs hn).1 hm
  refine ⟨fun _ => x,fun _ => y,fun _ => z,t.gate f (retain N 0 ε),
    fun _ => ⟨hx,hy,hz⟩,truncated_three he hs hn ?_, fun _ => le_rfl⟩
  intro i j k
  simp only [gate_value et inj, sum_ite_eq, mem_univ, if_true]

theorem tree_price (hn : 0 < N) (hm : 0 < m) (he : 0 ≤ ε) (hs : ε < 1) :
    (1+2*delta a h)*B (block (retain N 0 ε) m) ∈ triSet a noG N m b q ε h := by
  let K := block (retain N 0 ε) m
  have k : 0 < K := (block_cover (omitted he hs hn).1 hm).1
  have e : (1+2*delta a h)*B K = cost3 a h K K 1 := by
    unfold delta cost3
    rw [B_one]
    ring
  rw [e]
  exact block_price hn hm he hs (exact_tree K) k k Nat.one_pos

theorem tri_reduction (hn : 0 < N) (hm : 0 < m) (hq : 1 ≤ q)
    (he : 0 ≤ ε) (hs : ε < 1) :
    Reduction (triSet a noG) a N m b q ε h :=
  ⟨fun _ hf => tri_terms hq hf, tree_price hn hm he hs⟩
