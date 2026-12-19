import ATG.Graded

/-! A linear form kills at most the preceding homogeneous piece in
each degree. This includes zero, repeated and dependent forms. -/
namespace ATG
open MvPolynomial Module Submodule Finset
noncomputable section

variable {σ F : Type} [Field F] {J K : PolyIdeal σ F} {s : ℝ}

theorem gradeLayer_finite [Finite σ] (J : PolyIdeal σ F) (n : ℕ) :
    Module.Finite F (gradeLayer J n) :=
  Module.Finite.of_fg ((homogeneousSubmodule_fg σ F n).map _)

theorem quotient_dimension [Finite σ] (i : J ≤ K) (n : ℕ) :
    gradeSize K n + finrank F ↥(gradeLayer J n ⊓
      LinearMap.ker (Ideal.Quotient.factorₐ F i).toLinearMap) = gradeSize J n := by
  let f := (Ideal.Quotient.factorₐ F i).toLinearMap
  have e : (gradeLayer J n).map f = gradeLayer K n := by
    rw [gradeLayer,← Submodule.map_comp]
    rfl
  letI := gradeLayer_finite J n
  rw [gradeSize,← e]
  exact cut_dimension _ _

theorem grade_mono [Finite σ] (i : J ≤ K) (n : ℕ) : gradeSize K n ≤ gradeSize J n :=
  Nat.le.intro (quotient_dimension i n)

theorem gradeSeries_mono [Finite σ] (i : J ≤ K) (hs : 0 < s) (hs' : s < 1) :
    gradeSeries K s ≤ gradeSeries J s :=
  (grade_summable _ hs hs').tsum_le_tsum
    (fun n => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (grade_mono i n)) (by positivity))
    (grade_summable _ hs hs')

theorem closed_linear {f : MvPolynomial σ F} (hf : f.IsHomogeneous 1) :
    DegreeClosed (Ideal.span {f}) := by
  simpa only [Set.range_const] using
    (closed_span (f := fun _ : Unit => f) (w := fun _ => 1) (fun _ => hf))

theorem linear_loss [Finite σ] (hJ : DegreeClosed J) {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous 1) (n : ℕ) :
    gradeSize J n ≤ gradeSize (J ⊔ Ideal.span {f}) n +
      (if n = 0 then 0 else gradeSize J (n-1)) := by
  let K := J ⊔ Ideal.span {f}
  have i : J ≤ K := le_sup_left
  let q := Ideal.Quotient.mkₐ F J
  let M := LinearMap.mulRight F (q f)
  let W := if n = 0 then (⊥ : Submodule F (MvPolynomial σ F ⧸ J)) else gradeLayer J (n-1)
  haveI : Module.Finite F W := by
    by_cases hn : n=0
    · have e₀ : W = ⊥ := if_pos hn
      rw [e₀]; infer_instance
    · have e₁ : W = gradeLayer J (n-1) := if_neg hn
      rw [e₁]; exact gradeLayer_finite ..
  have bound : gradeLayer J n ⊓ LinearMap.ker (Ideal.Quotient.factorₐ F i).toLinearMap ≤ W.map M := by
    rintro _ ⟨⟨p,hp,rfl⟩,k⟩
    have mem : p ∈ K := Ideal.Quotient.eq_zero_iff_mem.mp (LinearMap.mem_ker.mp k)
    obtain ⟨u,hu,v,hv,e⟩ := Submodule.mem_sup.mp mem
    obtain ⟨g,eg⟩ := Ideal.mem_span_singleton.mp hv
    have z : q (homogeneousComponent n u) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hJ u hu n)
    have hh : homogeneousComponent n p = p := homogeneousComponent_eq_self hp
    change q p ∈ W.map M
    rw [← hh,← e,map_add,map_add,z,zero_add,eg,mul_comm]
    change homogeneousComponent n (g*f) ∈ (W.map M).comap q.toLinearMap
    apply component_multiple hf
    intro j hj a ha
    subst n
    have hw : q a ∈ W := by
      simp only [W,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
      exact ⟨a,ha,rfl⟩
    exact ⟨q a,hw,(map_mul q a f).symm⟩
  have d := (Submodule.finrank_mono bound).trans (Submodule.finrank_map_le M W)
  rw [← quotient_dimension i n]
  apply Nat.add_le_add_left
  apply d.trans
  by_cases hn : n=0
  · simp [W,hn]
  · rw [if_neg hn]
    have e₁ : W = gradeLayer J (n-1) := if_neg hn
    exact le_of_eq (congrArg (fun S : Submodule F (MvPolynomial σ F ⧸ J) => finrank F S) e₁)

theorem linear_series [Finite σ] (hJ : DegreeClosed J) {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous 1) (hs : 0 < s) (hs' : s < 1) :
    (1-s)*gradeSeries J s ≤ gradeSeries (J ⊔ Ideal.span {f}) s := by
  let K := J ⊔ Ideal.span {f}
  let d : ℕ → ℝ := fun n => gradeSize J n
  have a : HasSum (fun n => d n*s^n) (gradeSeries J s) := (grade_summable J hs hs').hasSum
  have b : HasSum (fun n => (gradeSize K n:ℝ)*s^n) (gradeSeries K s) :=
    (grade_summable K hs hs').hasSum
  have c : HasSum (fun n => prevDim d n * s^n) (s*gradeSeries J s) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [prevDim,range_one,sum_singleton,zero_mul,sub_zero]
    exact (a.mul_left s).congr_fun fun n => by rw [pow_succ]; ring
  have h : gradeSeries J s ≤ gradeSeries K s + s*gradeSeries J s := by
    apply hasSum_le _ a (b.add c)
    intro n
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have w := linear_loss hJ hf n
    unfold d K
    cases n <;> simp only [if_true,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,
      prevDim] at w ⊢ <;> exact_mod_cast w
  change _ ≤ gradeSeries K s
  linarith

theorem many_linear_series [Finite σ] {ι : Type} [Fintype ι]
    (hJ : DegreeClosed J) {f : ι → MvPolynomial σ F}
    (hf : ∀ i, (f i).IsHomogeneous 1) (hs : 0 < s) (hs' : s < 1) :
    (1-s)^Fintype.card ι*gradeSeries J s ≤ gradeSeries (J ⊔ Ideal.span (Set.range f)) s := by
  classical
  suffices g : ∀ t : Finset ι,
      DegreeClosed (J ⊔ Ideal.span (f '' (t : Set ι))) ∧
      (1-s)^t.card*gradeSeries J s ≤ gradeSeries (J ⊔ Ideal.span (f '' (t : Set ι))) s by
    simpa using (g univ).2
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using hJ
  | @insert i t hi ih =>
    rw [coe_insert,Set.image_insert_eq,Ideal.span_insert,sup_comm (Ideal.span {f i}),
      ← sup_assoc,card_insert_of_notMem hi,pow_succ',mul_assoc]
    exact ⟨closed_sup ih.1 (closed_linear (hf i)),
      (mul_le_mul_of_nonneg_left ih.2 (sub_pos.mpr hs').le).trans
        (linear_series ih.1 (hf i) hs hs')⟩
