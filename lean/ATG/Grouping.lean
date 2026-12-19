import ATG.Minor
import ATG.Four

namespace ATG
open Finset
noncomputable section

/-! Edges are 12,23,34,13,24,14 in order. -/
structure Quad (I : Type) (a b c p q r : ℕ) where
  one : I → Fin a → Fin p → Fin r → ℂ
  two : I → Fin a → Fin b → Fin q → ℂ
  three : I → Fin p → Fin b → Fin c → ℂ
  four : I → Fin r → Fin q → Fin c → ℂ

variable {I : Type} {a b c p q r : ℕ}

def Quad.value (t : Quad I a b c p q r) (A B C D : I) :=
  ∑ i, ∑ j, ∑ l, ∑ d, ∑ m, ∑ k,
    t.one A i d m * t.two B i j l * t.three C d j k * t.four D m l k

def Quad.groupLeft (t : Quad I a b c p q r) : Tri I a (b*q) (p*r) where
  left A i dm := t.one A i (finProdFinEquiv.symm dm).1 (finProdFinEquiv.symm dm).2
  right C dm jl := ∑ k, t.three C (finProdFinEquiv.symm dm).1 (finProdFinEquiv.symm jl).1 k *
    t.four C (finProdFinEquiv.symm dm).2 (finProdFinEquiv.symm jl).2 k
  out B i jl := t.two B i (finProdFinEquiv.symm jl).1 (finProdFinEquiv.symm jl).2

def Quad.groupRight (t : Quad I a b c p q r) : Tri I (b*p) c (q*r) where
  left A jd lm := ∑ i, t.one A i (finProdFinEquiv.symm jd).2 (finProdFinEquiv.symm lm).2 *
    t.two A i (finProdFinEquiv.symm jd).1 (finProdFinEquiv.symm lm).1
  right D lm k := t.four D (finProdFinEquiv.symm lm).2 (finProdFinEquiv.symm lm).1 k
  out C jd k := t.three C (finProdFinEquiv.symm jd).2 (finProdFinEquiv.symm jd).1 k

theorem sum_join (f : Fin (a*b) → ℂ) :
    ∑ k, f k = ∑ i : Fin a, ∑ j : Fin b, f (finProdFinEquiv (i,j)) := by
  rw [← Equiv.sum_comp finProdFinEquiv f, Fintype.sum_prod_type]

theorem Quad.left_value (t : Quad I a b c p q r) (A D B : I) :
    t.groupLeft.value A D B = t.value A B D D := by
  simp only [groupLeft,Tri.value,value,sum_join,Equiv.symm_apply_apply,mul_sum,sum_mul]
  repeat' (apply sum_congr rfl; intro _ _)
  ring

theorem permute_six (f : Fin a → Fin b → Fin q → Fin p → Fin r → Fin c → ℂ) :
    (∑ i, ∑ j, ∑ l, ∑ d, ∑ m, ∑ k, f i j l d m k) =
    (∑ j, ∑ d, ∑ k, ∑ l, ∑ m, ∑ i, f i j l d m k) := by
  conv_lhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  conv_lhs =>
    arg 2; ext i
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  conv_lhs =>
    arg 2; ext i
    arg 2; ext l
    rw [sum_comm]
  conv_lhs =>
    arg 2; ext i
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_comm]
  exact sum_congr rfl fun l _ => sum_comm

theorem Quad.right_value (t : Quad I a b c p q r) (A D C : I) :
    t.groupRight.value A D C = t.value A A C D := by
  unfold Quad.value
  rw [permute_six]
  simp only [groupRight,Tri.value,sum_join,Equiv.symm_apply_apply,sum_mul]
  repeat' (apply sum_congr rfl; intro _ _)
  ring

abbrev Hyper (N : ℕ) := Fin N × Fin N × Fin N × Fin N

def diagonal4 (N : ℕ) (w : Hyper N) : ℤ :=
  if w.1 = w.2.1 ∧ w.2.1 = w.2.2.1 ∧ w.2.2.1 = w.2.2.2 then 1 else 0

def Quad.array {N : ℕ} (t : Quad (Fin N) a b c p q r) (w : Hyper N) :=
  t.value w.1 w.2.1 w.2.2.1 w.2.2.2

theorem Quad.prefix_cuts {N R : ℕ} (t : Quad (Fin N) a b c p q r) (f : Fin R ↪ Fin N)
    (hf : ∀ i : Hyper N, i.1 ∈ Set.range f → ∃ m : ℤ,
      (m : ℂ) = t.array i ∧ m ≡ diagonal4 N i [ZMOD 2]) :
    R ≤ a*(p*r) ∧ R ≤ (b*p)*(q*r) ∧ R ≤ c*(q*r) := by
  refine ⟨(t.groupLeft.restrict f).left_cut ?_, (t.groupRight.restrict f).left_cut ?_,
    (t.groupRight.restrict f).right_cut ?_⟩
  · intro i j
    obtain ⟨m,eq,d⟩ := hf (f i,f j,f j,f j) ⟨i,rfl⟩
    refine ⟨m,?_,by simpa [diagonal4,f.injective.eq_iff] using d⟩
    change _ = t.groupLeft.value (f i) (f j) (f j)
    rw [t.left_value]; exact eq
  · intro i j
    obtain ⟨m,eq,d⟩ := hf (f i,f i,f j,f j) ⟨i,rfl⟩
    refine ⟨m,?_,by simpa [diagonal4,f.injective.eq_iff] using d⟩
    change _ = t.groupRight.value (f i) (f j) (f j)
    rw [t.right_value]; exact eq
  · intro i j
    obtain ⟨m,eq,d⟩ := hf (f i,f i,f i,f j) ⟨i,rfl⟩
    refine ⟨m,?_,by simpa [diagonal4,f.injective.eq_iff] using d⟩
    change _ = t.groupRight.value (f i) (f j) (f i)
    rw [t.right_value]; exact eq

theorem projected_four {N Q : ℕ} {ε : ℝ} {noG : Bool} (t : Quad (Fin N) a b c p q r)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hQ : 1 ≤ Q) (hR : 0 < retain N 0 ε)
    (h : Meets N 0 Q ε noG (diagonal4 N) t.array) : Four (retain N 0 ε) a b c p q r := by
  obtain ⟨f,hf⟩ := h.restrict hQ Prod.fst
  have hI : 0 < Fintype.card (Fin (retain N 0 ε)) := by simpa
  refine ⟨hb,hp,hq,hr,t.prefix_cuts f hf,?_,?_⟩
  · choose T ht hmod using fun i j k => hf (f i,f k,f j,f j) ⟨i,rfl⟩
    have d : ModDiag T := by
      intro i j k
      simpa [diagonal4,diag3, f.injective.eq_iff, eq_comm] using hmod i j k
    have e : ∀ i j k, (T i j k : ℂ) = (t.groupLeft.restrict f).value i j k := by
      intro i j k
      change _ = t.groupLeft.value (f i) (f j) (f k)
      rw [t.left_value]; exact ht i j k
    simpa using capacity_single _ d e hI ha (Nat.mul_pos hb hq) (Nat.mul_pos hp hr)
  · choose T ht hmod using fun i j k => hf (f i,f i,f k,f j) ⟨i,rfl⟩
    have d : ModDiag T := by
      intro i j k
      simpa [diagonal4,diag3, f.injective.eq_iff, eq_comm] using hmod i j k
    have e : ∀ i j k, (T i j k : ℂ) = (t.groupRight.restrict f).value i j k := by
      intro i j k
      change _ = t.groupRight.value (f i) (f j) (f k)
      rw [t.right_value]; exact ht i j k
    simpa using capacity_single _ d e hI (Nat.mul_pos hb hp) hc (Nat.mul_pos hq hr)
