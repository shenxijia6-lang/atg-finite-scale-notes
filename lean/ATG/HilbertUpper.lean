import ATG.HilbertCount

namespace ATG
open Finset Module Submodule
noncomputable section
variable {I P K : Type} [Fintype I] [Fintype P] [CommRing K] [Algebra ℂ K]
  {u v : I → K} {r : P → K}

abbrev NormalAt (I : Type) [Fintype I] (n k : ℕ) :=
  {c : I → ChoiceDeg n // goodWt c ≤ k}

def normalEval (u v : I → K) (n k : ℕ) (c : NormalAt I n k) :=
  mon u (fun i => leftDeg (c.val i)) * mon v (fun i => rightDeg (c.val i))

def normalSpace (u v : I → K) (n k : ℕ) := span ℂ (Set.range (normalEval u v n k))

theorem normal_member (u v : I → K) {n k : ℕ} (hk : k ≤ n) (a b : I → ℕ)
    (w : wt a+wt b ≤ k) (d : ∀ i, a i = 0 ∨ b i = 0) :
    mon u a*mon v b ∈ normalSpace u v n k := by
  let c : I → ChoiceDeg n := fun i => if h : b i = 0 then
    .inl ⟨a i, by have := le_wt a i; omega⟩ else
    .inr ⟨b i-1,by have := le_wt b i; omega⟩
  have hl (i) : leftDeg (c i) = a i := by
    unfold c; split
    · rfl
    next h => exact ((d i).resolve_right h).symm
  have hr (i) : rightDeg (c i) = b i := by
    unfold c; split
    next h => exact h.symm
    next h => change b i-1+1 = _; omega
  have hw : goodWt c ≤ k := by simpa only [goodWt,hl,hr,wt] using w
  apply subset_span
  exact ⟨⟨c,hw⟩,by simp only [normalEval,hl,hr]⟩

omit [Fintype P] in
theorem normal_reduce [DecidableEq I] {T : I → I → I → ℤ}
    (hT : ModDiag T) (h : ∀ i, equation T u v i ∈ relSpace r * linSpace u v r)
    {n k : ℕ} (hk : k ≤ n) :
    linSpace u v r ^ k ≤ normalSpace u v n k ⊔ relations (linSpace u v r) (relSpace r) k := by
  classical
  cases k with
  | zero =>
    rw [pow_zero,Submodule.one_le]
    have e := normal_member u v hk 0 0 (by simp [wt]) (by simp)
    exact mem_sup_left (by simpa only [mon,Pi.zero_apply,pow_zero,prod_const_one,mul_one] using e)
  | succ k =>
    rw [relations]
    apply (split_degree u v r k).trans
    refine sup_le ?_ le_sup_right
    letI := pairFinite (I := I) (k+1)
    let S := normalSpace u v n (k+1) ⊔ relSpace r * linSpace u v r ^ k
    rw [pureSpace,span_le]
    rintro _ ⟨p,rfl⟩
    apply parityRows S (uv u v (n := k+1)) _ p
    rintro ⟨⟨a,b⟩,w⟩
    change wt a + wt b ≤ k+1 at w
    by_cases t : ∀ i, a i = 0 ∨ b i = 0
    · let p : PairDeg I (k+1) := ⟨(a,b),w⟩
      refine ⟨fun j => if p = j then 1 else 0, fun j => by simp [p], ?_⟩
      simp only [apply_ite Int.cast, Int.cast_one, Int.cast_zero, ite_smul, one_smul,
        zero_smul, sum_ite_eq, mem_univ, if_true]
      exact mem_sup_left (normal_member u v hk a b w t)
    push Not at t
    obtain ⟨i,ha,hb⟩ := t
    obtain ⟨d,rfl⟩ := inc_exists a i ha
    obtain ⟨e,rfl⟩ := inc_exists b i hb
    simp only [wt_inc] at w
    let shift : I → I → PairDeg I (k+1) := fun l m =>
      ⟨(inc d l,inc e m),by simp only [wt_inc]; exact w⟩
    obtain ⟨c,hc,he⟩ := liftedRow hT (uv u v) shift i
    refine ⟨c,hc,?_⟩
    rw [he]
    exact mem_sup_right (mixed_row h d e i w)

theorem normal_bound [DecidableEq I] {T : I → I → I → ℤ}
    (hT : ModDiag T) (h : ∀ i, equation T u v i ∈ relSpace r * linSpace u v r)
    {n k : ℕ} (hk : k ≤ n) :
    hilbert (linSpace u v r) (relSpace r) k ≤ countLe (goodWt (I := I) (n := n)) k := by
  classical
  let L := linSpace u v r
  let W := relSpace r
  let A := normalSpace u v n k
  have hw : W ≤ L := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact lin_r _ _ _ _
  haveI : Module.Finite ℂ ↥(L^k) := finite_lin u v r k
  haveI := finiteDimensional_of_le (relations_le hw k)
  haveI : Module.Finite ℂ A := Module.Finite.span_of_finite _ (Set.finite_range (normalEval u v n k))
  have w : finrank ℂ ↥(L^k) ≤ finrank ℂ A + finrank ℂ (relations L W k) :=
    (finrank_mono (normal_reduce hT h hk)).trans (finrank_add_le_finrank_add_finrank _ _)
  have b : finrank ℂ A ≤ Fintype.card (NormalAt I n k) :=
    finrank_range_le_card (R := ℂ) (normalEval u v n k)
  apply sub_le_iff_le_add.mpr
  unfold countLe
  rw [← Fintype.card_subtype]
  exact_mod_cast w.trans (Nat.add_le_add_right b _)
