import ATG.HilbertCount

/-! Convergence for 0 < s < 1. Monomials in a finite list of generators
span every filtered piece, regardless of their algebraic relations. -/
namespace ATG
open Finset Submodule Module Filter Topology
noncomputable section

variable {D I P K : Type} [Fintype D] [Fintype I] [Fintype P]
    [CommRing K] [Algebra ℂ K] {s : ℝ}

def generators (x : D → K) := span ℂ {w | w = 1 ∨ w ∈ Set.range x}

theorem generated_powers (x : D → K) (k : ℕ) :
    generators x ^ k ≤ span ℂ (Set.range (fun a : {a : D → ℕ // wt a ≤ k} => mon x a.val)) := by
  classical
  induction k with
  | zero =>
    rw [pow_zero,Submodule.one_le]
    exact subset_span ⟨⟨0,by simp [wt]⟩,by simp [mon]⟩
  | succ k ih =>
    rw [pow_succ]
    apply (mul_le_mul_left ih _).trans
    unfold generators
    rw [span_mul_span,span_le]
    rintro _ ⟨_,⟨⟨a,ha⟩,rfl⟩,_,rfl|⟨i,rfl⟩,rfl⟩
    · change mon x a * 1 ∈ span ℂ _
      rw [mul_one]
      exact subset_span ⟨⟨a,Nat.le_succ_of_le ha⟩,rfl⟩
    · exact subset_span ⟨⟨inc a i,by rw [wt_inc]; omega⟩,mon_inc x a i⟩

theorem generated_dimension [DecidableEq D] (x : D → K) {k n : ℕ} (hk : k ≤ n) :
    (finrank ℂ ↥(generators x ^ k) : ℝ) ≤ countLe (freeWt (D := D) (n := n)) k := by
  let A := {a : D → Fin (n+1) // freeWt a ≤ k}
  let b := fun a : A => mon x (fun i => (a.val i).val)
  have sub : generators x ^ k ≤ span ℂ (Set.range b) := by
    apply (generated_powers x k).trans
    apply span_mono
    rintro _ ⟨⟨a,ha⟩,rfl⟩
    let c : D → Fin (n+1) := fun i => ⟨a i,Nat.lt_succ_of_le ((le_wt a i).trans (ha.trans hk))⟩
    exact ⟨⟨c,ha⟩,rfl⟩
  haveI : Module.Finite ℂ (span ℂ (Set.range b)) :=
    Module.Finite.span_of_finite _ (Set.finite_range b)
  have t := (finrank_mono sub).trans (finrank_range_le_card b)
  unfold countLe
  rw [← Fintype.card_subtype]
  exact Nat.cast_le.mpr t

theorem free_upper (D : Type) [Fintype D] [DecidableEq D] (hs : 0 ≤ s) (hs' : s < 1) (n : ℕ) :
    (1-s)*discount s n (countLe (freeWt (D := D) (n := n))) ≤
      ((1-s)⁻¹)^Fintype.card D := by
  rw [count_series]
  apply le_trans (b := ∑ a : D → Fin (n+1), s^freeWt a)
  · apply sum_le_sum
    intro a _
    split <;> linarith [show 0 ≤ s^n by positivity,show 0 ≤ s^freeWt a by positivity]
  rw [show (∑ a : D → Fin (n+1), s^freeWt a) =
    (∑ i ∈ range (n+1),s^i)^Fintype.card D by
      rw [← Fin.sum_univ_eq_sum_range (fun i => s^i)]
      exact weight_product D (Fin (n+1)) Fin.val s]
  apply pow_le_pow_left₀ (sum_nonneg fun _ _ => pow_nonneg hs _)
  rw [← one_div,le_div_iff₀ (sub_pos.mpr hs'),geom_sum_mul_neg]
  exact sub_le_self _ (by positivity)

omit [Fintype I] [Fintype P] in
theorem generate_lin (u v : I → K) (r : P → K) :
    linSpace u v r = generators (Sum.elim u (Sum.elim v r)) := by
  unfold linSpace generators
  congr 1
  ext x
  simp only [Set.mem_setOf_eq,Set.mem_range,Sum.exists,Sum.elim_inl,Sum.elim_inr]

theorem hilbert_summable (u v : I → K) (r : P → K) {W : Submodule ℂ K}
    (hw : W ≤ linSpace u v r) (hs : 0 < s) (hs' : s < 1) :
    Summable (fun k => hilbert (linSpace u v r) W k*s^k) := by
  classical
  let D := I ⊕ I ⊕ P
  have sp := sub_pos.mpr hs'
  apply summable_of_sum_range_le
    (fun n => mul_nonneg (hilbert_nonneg hw (finite_lin u v r) n) (pow_nonneg hs.le _))
    (c := ((1-s)⁻¹)^Fintype.card D/(1-s))
  intro n
  rw [le_div_iff₀' sp]
  apply le_trans _ (free_upper D hs.le hs' n)
  apply mul_le_mul_of_nonneg_left _ sp.le
  apply discount_mono hs.le
  intro k hk
  unfold hilbert
  apply (sub_le_self _ (Nat.cast_nonneg _)).trans
  rw [generate_lin]
  exact generated_dimension _ hk.le
