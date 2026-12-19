import ATG.Parity
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring

/-!
Finite degree filtration for the dimension count. P indexes the linear
relations X-Au, Y-Bv. I indexes retained output labels.
-/
namespace ATG
open Finset Submodule
noncomputable section

variable {I P K : Type} [Fintype I] [CommRing K] [Algebra ℂ K]

def wt (a : I → ℕ) := ∑ i, a i
def mon (u : I → K) (a : I → ℕ) := ∏ i, u i ^ a i

theorem le_wt (a : I → ℕ) (i : I) : a i ≤ wt a :=
  single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ _)

def inc [DecidableEq I] (a : I → ℕ) (i : I) := fun j => a j + if j = i then 1 else 0

@[simp] theorem wt_inc [DecidableEq I] (a : I → ℕ) (i : I) : wt (inc a i) = wt a + 1 := by
  simp [wt, inc, sum_add_distrib]

omit [Algebra ℂ K] in
@[simp] theorem mon_inc [DecidableEq I] (u : I → K) (a : I → ℕ) (i : I) :
    mon u (inc a i) = mon u a * u i := by
  simp only [mon, inc, pow_add, prod_mul_distrib]
  simp

omit [Fintype I] in
theorem inc_exists [DecidableEq I] (a : I → ℕ) (i : I) (ha : a i ≠ 0) :
    ∃ b, a = inc b i := by
  refine ⟨fun j => a j - if j = i then 1 else 0, ?_⟩
  funext j
  by_cases h : j = i
  · subst j; simp [inc]; omega
  · simp [inc,h]

abbrev PairDeg (I : Type) [Fintype I] (n : ℕ) :=
  {p : (I → ℕ) × (I → ℕ) // wt p.1 + wt p.2 ≤ n}

abbrev pairFinite (n : ℕ) : Fintype (PairDeg I n) := by
  classical
  let code : PairDeg I n → (I → Fin (n+1)) × (I → Fin (n+1)) := fun p =>
    (fun i => ⟨p.val.1 i, by have := p.property; have := le_wt p.val.1 i; omega⟩,
     fun i => ⟨p.val.2 i, by have := p.property; have := le_wt p.val.2 i; omega⟩)
  apply Fintype.ofInjective code
  intro p q h
  apply Subtype.ext
  exact Prod.ext (funext fun i => congrArg (fun w => (w.1 i).val) h)
    (funext fun i => congrArg (fun w => (w.2 i).val) h)

def uv (u v : I → K) {n : ℕ} (p : PairDeg I n) :=
  mon u p.val.1 * mon v p.val.2

def pureSpace (u v : I → K) (n : ℕ) :=
  span ℂ (Set.range (uv u v (n := n)))

def linSpace (u v : I → K) (r : P → K) : Submodule ℂ K :=
  span ℂ {x | x = 1 ∨ x ∈ Set.range u ∨ x ∈ Set.range v ∨ x ∈ Set.range r}

def relSpace (r : P → K) := span ℂ (Set.range r)

section
omit [Fintype I]
theorem lin_one (u v : I → K) (r : P → K) : (1:K) ∈ linSpace u v r :=
  subset_span (Or.inl rfl)
theorem lin_u (u v : I → K) (r : P → K) (i : I) : u i ∈ linSpace u v r :=
  subset_span (Or.inr (Or.inl ⟨i,rfl⟩))
theorem lin_v (u v : I → K) (r : P → K) (i : I) : v i ∈ linSpace u v r :=
  subset_span (Or.inr (Or.inr (Or.inl ⟨i,rfl⟩)))
theorem lin_r (u v : I → K) (r : P → K) (p : P) : r p ∈ linSpace u v r :=
  subset_span (Or.inr (Or.inr (Or.inr ⟨p,rfl⟩)))
theorem rel_mem (r : P → K) (p : P) : r p ∈ relSpace r := subset_span ⟨p,rfl⟩

end

theorem mon_power {L : Submodule ℂ K} (u : I → K) (hu : ∀ i, u i ∈ L) (a : I → ℕ) :
    mon u a ∈ L ^ wt a := by
  classical
  unfold mon wt
  induction (univ : Finset I) using Finset.induction_on with
  | empty => simp [Submodule.mem_one]; exact ⟨1,map_one _⟩
  | @insert i s hi ih =>
    rw [sum_insert hi, pow_add, prod_insert hi]
    exact mul_mem_mul (L.pow_mem_pow (hu i) _) ih

theorem uv_power (u v : I → K) (r : P → K) {n : ℕ} (p : PairDeg I n) :
    uv u v p ∈ linSpace u v r ^ n := by
  have h := mul_mem_mul (mon_power u (lin_u u v r) p.val.1)
    (mon_power v (lin_v u v r) p.val.2)
  rw [← pow_add] at h
  exact (pow_le_pow_right₀ (one_le.mpr (lin_one u v r)) p.property) h

theorem pure_one (u v : I → K) : (1:K) ∈ pureSpace u v 0 := by
  apply subset_span
  exact ⟨⟨(0,0),by simp [wt]⟩, by simp [uv,mon]⟩

theorem lin_pure (u v : I → K) (r : P → K) (n : ℕ) :
    linSpace u v r * pureSpace u v n ≤
      pureSpace u v (n+1) ⊔ relSpace r * linSpace u v r ^ n := by
  classical
  unfold linSpace pureSpace
  rw [span_mul_span, span_le]
  rintro _ ⟨x,hx,_,⟨p,rfl⟩,rfl⟩
  obtain ⟨⟨a,b⟩,h⟩ := p
  change wt a + wt b ≤ n at h
  rcases hx with rfl|⟨i,rfl⟩|⟨i,rfl⟩|⟨p,rfl⟩
  · simp only [one_mul]
    exact mem_sup_left (subset_span ⟨⟨(a,b),by exact Nat.le_succ_of_le h⟩,rfl⟩)
  · apply mem_sup_left
    apply subset_span
    refine ⟨⟨(inc a i,b), by simp only [wt_inc]; omega⟩, ?_⟩
    simp only [uv,mon_inc]; ring
  · apply mem_sup_left
    apply subset_span
    refine ⟨⟨(a,inc b i), by simp only [wt_inc]; omega⟩, ?_⟩
    simp only [uv,mon_inc]; ring
  · exact mem_sup_right (mul_mem_mul (rel_mem r p) (uv_power u v r _))

theorem split_degree (u v : I → K) (r : P → K) (n : ℕ) :
    linSpace u v r ^ (n+1) ≤ pureSpace u v (n+1) ⊔ relSpace r * linSpace u v r ^ n := by
  induction n with
  | zero =>
    rw [pow_succ']
    have h : linSpace u v r ^ 0 ≤ pureSpace u v 0 := by
      rw [pow_zero]; exact one_le.mpr (pure_one u v)
    exact le_trans (mul_le_mul_right h _) (lin_pure u v r 0)
  | succ n ih =>
    rw [pow_succ']
    apply le_trans (mul_le_mul_right ih _)
    rw [Submodule.mul_sup, mul_left_comm (linSpace u v r) (relSpace r), ← pow_succ']
    exact sup_le (lin_pure u v r (n+1)) le_sup_right
