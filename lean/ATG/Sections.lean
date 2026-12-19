import ATG.Degree
import Mathlib.Algebra.Group.Pointwise.Set.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! §4, Step 2. Cumulative degrees are used throughout. The degree-n
relations are linear forms times elements of degree at most n-1. -/
namespace ATG
open Module Submodule Finset
open scoped Pointwise
noncomputable section

variable {K : Type} [CommRing K] [Algebra ℂ K]

def relations (L W : Submodule ℂ K) : ℕ → Submodule ℂ K
  | 0 => ⊥
  | n+1 => W * L^n

def hilbert (L W : Submodule ℂ K) (n : ℕ) :=
  (finrank ℂ (L^n : Submodule ℂ K) : ℝ) - finrank ℂ (relations L W n)

theorem finite_lin {I P : Type} [Fintype I] [Fintype P] (u v : I → K) (r : P → K) (n : ℕ) :
    Module.Finite ℂ ↥(linSpace u v r ^ n) := by
  let A : Set K := insert 1 (Set.range u ∪ (Set.range v ∪ Set.range r))
  have e : linSpace u v r = span ℂ A := rfl
  have f : A.Finite := ((Set.finite_range u).union
    ((Set.finite_range v).union (Set.finite_range r))).insert _
  rw [e,Submodule.span_pow]
  apply Module.Finite.span_of_finite
  induction n with
  | zero => rw [pow_zero]; exact Set.finite_singleton _
  | succ n ih => rw [pow_succ]; exact ih.mul f

variable {L W : Submodule ℂ K}

theorem relations_le (hw : W ≤ L) (n : ℕ) : relations L W n ≤ L^n := by
  cases n with
  | zero => exact bot_le
  | succ n => rw [relations,pow_succ']; exact mul_le_mul_left hw _

theorem hilbert_nonneg (hw : W ≤ L) (fin : ∀ n : ℕ, Module.Finite ℂ ↥(L^n)) (n : ℕ) :
    0 ≤ hilbert L W n := by
  haveI := fin n
  exact sub_nonneg.mpr (Nat.cast_le.mpr (finrank_mono (relations_le hw n)))

theorem section_rank {A B D : Submodule ℂ K} [Module.Finite ℂ B] [Module.Finite ℂ D]
    (ab : A ≤ B) {x : K} (hx : (ℂ ∙ x)*A ≤ D) :
    finrank ℂ ↥(D ⊔ (ℂ ∙ x)*B) + finrank ℂ A ≤ finrank ℂ D + finrank ℂ B := by
  obtain ⟨C,hC⟩ := A.exists_isCompl
  let E := C ⊓ B
  have s : A ⊔ E = B := by
    rw [show E = C ⊓ B from rfl, ← sup_inf_assoc_of_le C ab,hC.sup_eq_top,top_inf_eq]
  have i : A ⊓ E = ⊥ := by
    unfold E
    rw [← inf_assoc,hC.inf_eq_bot,bot_inf_eq]
  haveI := finiteDimensional_of_le ab
  haveI := finiteDimensional_of_le (show E ≤ B from inf_le_right)
  have rank := finrank_sup_add_finrank_inf_eq A E
  rw [s,i,finrank_bot,add_zero] at rank
  let M := E.map (LinearMap.mulLeft ℂ x)
  have mapEq : (ℂ ∙ x)*E = M := by
    ext k
    unfold M
    rw [mem_span_singleton_mul,Submodule.mem_map]
    rfl
  have eq : D ⊔ (ℂ ∙ x)*B = D ⊔ M := by
    rw [← s,Submodule.mul_sup,← sup_assoc,sup_eq_left.mpr hx,mapEq]
  have w := finrank_map_le (LinearMap.mulLeft ℂ x) E
  rw [eq]
  change finrank ℂ M ≤ _ at w
  have d := finrank_add_le_finrank_add_finrank D M
  omega

-- No independence or regular-sequence assumption on the linear forms.
theorem section_loss (hw : W ≤ L) (fin : ∀ n : ℕ, Module.Finite ℂ ↥(L^n))
    {x : K} (hx : x ∈ L) (n : ℕ) :
    hilbert L W (n+1) ≤ hilbert L (W ⊔ ℂ ∙ x) (n+1) + hilbert L W n := by
  have e : (ℂ ∙ x) * relations L W n ≤ relations L W (n+1) := by
    cases n with
    | zero => rw [relations,Submodule.mul_bot]; exact bot_le
    | succ n =>
      rw [relations,relations,mul_left_comm,pow_succ']
      exact mul_le_mul_right (mul_le_mul_left (span_le.mpr (Set.singleton_subset_iff.mpr hx)) _) _
  haveI := fin n
  haveI := fin (n+1)
  haveI := finiteDimensional_of_le (relations_le hw (n+1))
  have h := section_rank (relations_le hw n) e
  have h' : (finrank ℂ ↥(relations L W (n+1) ⊔ (ℂ ∙ x)*L^n) : ℝ) +
      finrank ℂ (relations L W n) ≤
      finrank ℂ (relations L W (n+1)) + (finrank ℂ ↥(L^n) : ℝ) := by exact_mod_cast h
  have eq : relations L (W ⊔ ℂ ∙ x) (n+1) = relations L W (n+1) ⊔ (ℂ ∙ x)*L^n :=
    Submodule.sup_mul ..
  unfold hilbert
  rw [eq]
  linarith

def discount (s : ℝ) (n : ℕ) (f : ℕ → ℝ) := ∑ k ∈ range n, f k*s^k

theorem discount_mono {s : ℝ} (hs : 0 ≤ s) {f g : ℕ → ℝ} {n : ℕ}
    (h : ∀ k < n, f k ≤ g k) : discount s n f ≤ discount s n g :=
  sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (h k (mem_range.mp hk)) (by positivity)

theorem discount_step {s : ℝ} (hs : 0 ≤ s) {f g : ℕ → ℝ}
    (hf : ∀ n, 0 ≤ f n) (h0 : f 0 = g 0) (h : ∀ n, f (n+1) ≤ g (n+1)+f n) (n : ℕ) :
    (1-s)*discount s n f ≤ discount s n g := by
  cases n with
  | zero => simp [discount]
  | succ n =>
    have e : discount s (n+1) f ≤ discount s (n+1) g + s * discount s n f := by
      unfold discount
      rw [sum_range_succ',sum_range_succ' (fun k => g k*s^k),h0,add_right_comm _ (g 0 * s^0),
        mul_sum,← sum_add_distrib]
      apply add_le_add_left
      apply sum_le_sum
      intro i _
      rw [pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_right (h i) (by positivity : 0 ≤ s^i*s)]
    have u : discount s n f ≤ discount s (n+1) f := by
      unfold discount
      rw [sum_range_succ]
      exact le_add_of_nonneg_right (mul_nonneg (hf _) (by positivity))
    linarith [mul_le_mul_of_nonneg_left u hs]

theorem linear_sections {P : Type} [Fintype P] (r : P → K)
    (hr : ∀ i, r i ∈ L) (fin : ∀ n : ℕ, Module.Finite ℂ ↥(L^n))
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (n : ℕ) :
    (1-s)^Fintype.card P * discount s n (hilbert L ⊥) ≤
      discount s n (hilbert L (relSpace r)) := by
  classical
  suffices H : ∀ A : Finset P,
      (1-s)^A.card * discount s n (hilbert L ⊥) ≤
        discount s n (hilbert L (span ℂ (r '' (A : Set P)))) by
    simpa [relSpace] using H univ
  intro A
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    let W := span ℂ (r '' (A : Set P))
    have hw : W ≤ L := by
      apply span_le.mpr
      rintro _ ⟨j,_,rfl⟩; exact hr j
    have v := discount_step hs (hilbert_nonneg hw fin)
      (show hilbert L W 0 = hilbert L (W ⊔ ℂ ∙ r i) 0 from rfl)
      (section_loss hw fin (hr i)) n
    rw [card_insert_of_notMem hi, pow_succ',mul_assoc,coe_insert,Set.image_insert_eq,
      span_insert,sup_comm]
    exact (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hs')).trans v
