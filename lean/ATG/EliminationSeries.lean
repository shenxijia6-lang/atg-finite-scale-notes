import ATG.EliminationMaps

namespace ATG
open MvPolynomial Submodule Module Finset
noncomputable section

variable {I E : Type} [Fintype I] {x y z j : E → ℕ}
  {T : I → I → I → ℤ} {s : ℝ}

theorem substitute_degree (t : Family I x y z) (n : ℕ) :
    (homogeneousSubmodule (Variables I x y z) ℂ n).map (substituteAll t).toLinearMap =
      homogeneousSubmodule (I ⊕ I) ℂ n := by
  have one : (homogeneousSubmodule (Variables I x y z) ℂ 1).map
      (substituteAll t).toLinearMap = homogeneousSubmodule (I ⊕ I) ℂ 1 := by
    apply le_antisymm
    · rw [homogeneousSubmodule_one_eq_span_X,Submodule.map_span]
      apply span_le.mpr
      rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
      simp only [AlgHom.toLinearMap_apply,substituteAll,aeval_X]
      rcases i with i|i|p
      · exact isHomogeneous_X ℂ _
      · exact isHomogeneous_X ℂ _
      · exact transpose_linear t p
    · intro p hp
      refine ⟨includeUV I x y z p,(show p.IsHomogeneous 1 from hp).rename_isHomogeneous,?_⟩
      change ((substituteAll t).comp (includeUV I x y z)) p = _
      rw [substitute_uv]; rfl
  rw [← homogeneousSubmodule_one_pow,Submodule.map_pow,one,homogeneousSubmodule_one_pow]

theorem eliminate_degree (t : Family I x y z) (n : ℕ) :
    (gradeLayer (sectionIdeal t) n).map (elimination t).toLinearEquiv.toLinearMap =
      gradeLayer (contractedIdeal t) n := by
  let e := (Ideal.Quotient.mkₐ ℂ (contractedIdeal t)).toLinearMap
  have w : (elimination t).toLinearEquiv.toLinearMap.comp
      (Ideal.Quotient.mkₐ ℂ (sectionIdeal t)).toLinearMap =
      e.comp (substituteAll t).toLinearMap := by rfl
  rw [gradeLayer,← Submodule.map_comp,w,Submodule.map_comp,substitute_degree]
  rfl

theorem eliminate_dimension (t : Family I x y z) (n : ℕ) :
    gradeSize (sectionIdeal t) n = gradeSize (contractedIdeal t) n := by
  rw [gradeSize,gradeSize,← eliminate_degree]
  exact ((elimination t).toLinearEquiv.finrank_map_eq _).symm

theorem eliminate_series (t : Family I x y z) (s : ℝ) :
    gradeSeries (sectionIdeal t) s = gradeSeries (contractedIdeal t) s := by
  unfold gradeSeries; simp_rw [eliminate_dimension]

theorem contracted_quadratic (t : Family I x y z) (e : Entries x y) :
    (contractedEntry t e).IsHomogeneous 2 := by
  rw [← substitute_equation]
  change _ ∈ homogeneousSubmodule (I ⊕ I) ℂ 2
  rw [← substitute_degree t]
  refine ⟨productEquation I x y z e,?_,rfl⟩
  rw [product_equation_rename]
  exact (product_quadratic x y z e).rename_isHomogeneous.rename_isHomogeneous

variable [Fintype E]

theorem output_equations (t : Family I x y z)
    (total : ∀ a b c, (T a b c : ℂ) = ∑ i, (t i).value a b c) (c : I) :
    equation T (uVar I) (vVar I) c =
      ∑ i, ∑ a, ∑ b, (t i).out c a b • contractedEntry t ⟨i,a,b⟩ := by
  unfold equation
  simp only [total]
  change bil (uVar I) (vVar I) (fun a b => ∑ i, (t i).value a b c) = _
  rw [bil_sum (uVar I) (vVar I) (fun i a b => (t i).value a b c)]
  exact sum_congr rfl fun i _ => (t i).contract _ _ _

theorem output_subset (t : Family I x y z)
    (total : ∀ a b c, (T a b c : ℂ) = ∑ i, (t i).value a b c) :
    outIdeal T ≤ contractedIdeal t := by
  apply Ideal.span_le.mpr
  rintro _ ⟨c,rfl⟩
  rw [SetLike.mem_coe,output_equations t total]
  apply Submodule.sum_mem; intro i _
  apply Submodule.sum_mem; intro a _
  apply Submodule.sum_mem; intro b _
  rw [MvPolynomial.smul_eq_C_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self _))

theorem output_relaxation (t : Family I x y z)
    (total : ∀ a b c, (T a b c : ℂ) = ∑ i, (t i).value a b c) (n : ℕ) :
    gradeSize (sectionIdeal t) n ≤ gradeSize (outIdeal T) n := by
  rw [eliminate_dimension]
  exact grade_mono (output_subset t total) n

theorem graded_lower (t : Family I x y z)
    (total : ∀ a b c, (T a b c : ℂ) = ∑ i, (t i).value a b c)
    (hx : ∀ i, j i ≤ x i) (hz : ∀ i, j i ≤ z i) (hs : 0 < s) (hs' : s < 1) :
    (1-s)^Fintype.card (AllSlots x y z) * ((1-s)⁻¹)^(Fintype.card (AllFree x y z j) +
      (Fintype.card I + Fintype.card I)) ≤ gradeSeries (outIdeal T) s := by
  have l := chart_grade_series y hx hz hs hs'
  have b := many_linear_series (zero_closed I x y z) (linearEq_degree t) hs hs'
  have p := sub_pos.mpr hs'
  rw [pow_add,← two_mul,mul_comm (_ ^ Fintype.card (AllFree x y z j))]
  calc
    _ ≤ (1-s)^Fintype.card (AllSlots x y z) * gradeSeries (zeroIdeal I x y z) s := by
      rw [zero_extension_series I x y z hs hs']
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l (by positivity))
        (by positivity)
    _ ≤ gradeSeries (sectionIdeal t) s := b
    _ = gradeSeries (contractedIdeal t) s := eliminate_series t s
    _ ≤ _ := gradeSeries_mono (output_subset t total) hs hs'
