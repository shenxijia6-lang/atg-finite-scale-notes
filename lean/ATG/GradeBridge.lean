import ATG.PowerSeries
import ATG.GradedSections

namespace ATG
open Module MvPolynomial Submodule
noncomputable section

variable {I : Type} [Fintype I] {T : I → I → I → ℤ}

theorem linear_power_split {K : Type} [CommRing K] [Algebra ℂ K]
    (M : Submodule ℂ K) (n : ℕ) :
    (1 ⊔ M)^(n+1) = (1 ⊔ M)^n ⊔ M^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih,Submodule.sup_mul,← pow_succ,Submodule.mul_sup,mul_one,← pow_succ,
      ← sup_assoc]
    have h : M^(n+1) ≤ (1 ⊔ M)^(n+1) := pow_le_pow_left' le_sup_right _
    rw [sup_eq_left.mpr h,ih]

omit [Fintype I] in
theorem uv_power_split (I : Type) (n : ℕ) :
    uvLinear I^(n+1) = uvLinear I^n ⊔ homogeneousSubmodule (I ⊕ I) ℂ (n+1) := by
  have h : uvLinear I = 1 ⊔ homogeneousSubmodule (I ⊕ I) ℂ 1 := by
    rw [homogeneousSubmodule_one_eq_span_X,Submodule.one_eq_span,← span_insert]
    unfold uvLinear linSpace
    congr 1
    ext f
    simp [uVar,vVar,Set.mem_range,Sum.exists]
  rw [h,linear_power_split,homogeneousSubmodule_one_pow]

theorem closed_output (T : I → I → I → ℤ) : DegreeClosed (outIdeal T) :=
  closed_span (w := fun _ => 2) (quadratic T)

theorem out_split (T : I → I → I → ℤ) (n : ℕ) :
    outLinear T^(n+1) = outLinear T^n ⊔ gradeLayer (outIdeal T) (n+1) := by
  have e := congrArg (Submodule.map (outMap T).toLinearMap) (uv_power_split I n)
  rw [Submodule.map_sup,Submodule.map_pow,Submodule.map_pow,map_uvLinear] at e
  exact e

theorem out_disjoint (T : I → I → I → ℤ) (n : ℕ) :
    outLinear T^n ⊓ gradeLayer (outIdeal T) (n+1) = ⊥ := by
  apply eq_bot_iff.mpr
  have e : outLinear T^n = (uvLinear I^n).map (outMap T).toLinearMap := by
    rw [Submodule.map_pow,map_uvLinear]; rfl
  rw [e]
  rintro z ⟨⟨f,hf,rfl⟩,⟨p,hp,e⟩⟩
  have d := (mem_restrictTotalDegree _ _ _).mp (uv_degree _ _ hf)
  have t : p-f ∈ outIdeal T := Ideal.Quotient.eq.mp e
  have c := closed_output T _ t (n+1)
  rw [map_sub,homogeneousComponent_eq_self hp,
    homogeneousComponent_eq_zero _ _ (Nat.lt_succ_of_le d),sub_zero] at c
  rw [Submodule.mem_bot,← e]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr c

theorem out_grade_dimension (T : I → I → I → ℤ) (k : ℕ) :
    hilbert (outLinear T) ⊥ k - prevDim (hilbert (outLinear T) ⊥) k =
      (gradeSize (outIdeal T) k:ℝ) := by
  have dim (n : ℕ) : hilbert (outLinear T) ⊥ n = (finrank ℂ ↥(outLinear T^n):ℝ) := by
    have h : relations (outLinear T) ⊥ n = ⊥ := by cases n <;> simp [relations]
    rw [hilbert,h,finrank_bot,Nat.cast_zero,sub_zero]
  cases k with
  | zero => rw [prevDim,dim,sub_zero,pow_zero,gradeSize,gradeLayer,
      homogeneousSubmodule_zero,Submodule.map_one]
  | succ k =>
    haveI : Module.Finite ℂ ↥(outLinear T^k) :=
      finite_lin _ _ (0 : Empty → OutputRing T) k
    haveI := gradeLayer_finite (outIdeal T) (k+1)
    have p := finrank_sup_add_finrank_inf_eq (outLinear T^k) (gradeLayer (outIdeal T) (k+1))
    rw [← out_split,out_disjoint,finrank_bot,add_zero] at p
    rw [prevDim,dim,dim,p,Nat.cast_add,add_sub_cancel_left,gradeSize]

theorem out_grade_series (T : I → I → I → ℤ) (s : ℝ) :
    hilbertSeries (outLinear T) ⊥ s = gradeSeries (outIdeal T) s := by
  unfold hilbertSeries gradeSeries
  simp_rw [out_grade_dimension]

theorem output_by_degree [DecidableEq I] (ht : ModDiag T) {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    hilbertSeries (outLinear T) ⊥ s ≤ ((1+s)/(1-s))^Fintype.card I := by
  rw [out_grade_series]
  exact graded_upper I ht hs hs'
