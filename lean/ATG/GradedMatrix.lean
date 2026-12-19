import ATG.Graded
import ATG.IntegralRanks

/-! Relations in degree k are spanned by multiples of the given forms
by monomials of the complementary degree. This constructs one and the
same integer matrix before changing the coefficient field. -/
namespace ATG
open Module MvPolynomial Submodule
noncomputable section

variable {σ ι F : Type} [Field F] {w k : ℕ}

abbrev Multiple (σ ι : Type) (w k : ℕ) :=
  ι × {d : σ →₀ ℕ // d.degree + w = k}

abbrev multipleFinite (σ ι : Type) [Finite σ] [Fintype ι] (w k : ℕ) :
    Fintype (Multiple σ ι w k) :=
  letI : Fintype {d : σ →₀ ℕ // d.degree + w = k} :=
    ((Finsupp.finite_of_degree_le (σ := σ) k).subset
      (show {d : σ →₀ ℕ | d.degree+w=k} ⊆ _ from fun _ h =>
        (Nat.le_add_right ..).trans (le_of_eq h))).fintype
  inferInstance

attribute [local instance] monDegFinite multipleFinite

def multipleForm {R : Type} [CommSemiring R] (g : ι → MvPolynomial σ R)
    (r : Multiple σ ι w k) :=
  monomial r.2.val 1 * g r.1

def relationMatrix {R : Type} [CommSemiring R] (g : ι → MvPolynomial σ R) (w k : ℕ) :
    Matrix (Multiple σ ι w k) (MonDeg σ k) R :=
  Matrix.of fun r d => coeff d.val (multipleForm g r)

theorem multiple_empty (σ ι : Type) (h : k < w) : IsEmpty (Multiple σ ι w k) :=
  ⟨fun r => by have := r.2.property; omega⟩

theorem relation_span {g : ι → MvPolynomial σ F}
    (hg : ∀ i, (g i).IsHomogeneous w) (k : ℕ) :
    homogeneousRelations (Ideal.span (Set.range g)) k =
      span F (Set.range (multipleForm (w := w) (k := k) g)) := by
  apply le_antisymm
  · rintro p ⟨hp,hJ⟩
    have e : homogeneousComponent k p = p := homogeneousComponent_eq_self hp
    rw [← e]
    apply component_span (w := fun _ => w) hg hJ
    intro i j e f hf
    rw [f.as_sum,Finset.sum_mul]
    apply Submodule.sum_mem
    intro d hd
    have deg : d.degree = j := by
      by_contra h
      exact (MvPolynomial.mem_support_iff.mp hd)
        ((show f.IsHomogeneous j from hf).coeff_eq_zero h)
    let r : Multiple σ ι w k := (i,⟨d,deg ▸ e⟩)
    have m : multipleForm g r ∈ span F (Set.range (multipleForm (w := w) (k := k) g)) :=
      subset_span (Set.mem_range_self r)
    have t := Submodule.smul_mem _ (coeff d f) m
    simpa only [multipleForm,r,← smul_mul_assoc,smul_monomial,smul_eq_mul,mul_one] using t
  · apply span_le.mpr
    rintro _ ⟨r,rfl⟩
    refine ⟨?_,Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self r.1))⟩
    have h := homogeneousSubmodule_mul r.2.val.degree w
      (Submodule.mul_mem_mul (isHomogeneous_monomial (1:F) (rfl : r.2.val.degree = _)) (hg r.1))
    rw [r.2.property] at h
    exact h

theorem relations_empty {g : ι → MvPolynomial σ F}
    (hg : ∀ i, (g i).IsHomogeneous w) (hk : k < w) :
    homogeneousRelations (Ideal.span (Set.range g)) k = ⊥ := by
  haveI := multiple_empty σ ι hk
  rw [relation_span hg,Set.range_eq_empty,span_empty]

theorem relation_dimension [Finite σ] [Fintype ι] {g : ι → MvPolynomial σ F}
    (hg : ∀ i, (g i).IsHomogeneous w) (k : ℕ) :
    finrank F (homogeneousRelations (Ideal.span (Set.range g)) k) =
      (relationMatrix g w k).rank := by
  let L := homogeneousRelations (Ideal.span (Set.range g)) k
  have h := LinearMap.finrank_range_of_inj
    (gradeCoordinates_injective L (n := k) inf_le_left)
  rw [LinearMap.range_domRestrict] at h
  rw [← h,Matrix.rank_eq_finrank_span_row]
  unfold L
  rw [relation_span hg,Submodule.map_span,← Set.range_comp]
  rfl

theorem grade_rank [Finite σ] [Fintype ι] {g : ι → MvPolynomial σ F}
    (hg : ∀ i, (g i).IsHomogeneous w) (k : ℕ) :
    gradeSize (Ideal.span (Set.range g)) k + (relationMatrix g w k).rank =
      Fintype.card (MonDeg σ k) := by
  rw [← relation_dimension hg,← full_dimension F]
  exact grade_dimension _ _

def castForms (F : Type) [Field F] (g : ι → MvPolynomial σ ℤ) (i : ι) :=
  MvPolynomial.map (Int.castRingHom F) (g i)

theorem cast_relationMatrix (F : Type) [Field F] (g : ι → MvPolynomial σ ℤ) (w k : ℕ) :
    relationMatrix (castForms F g) w k = (relationMatrix g w k).map (Int.castRingHom F) := by
  ext r d
  simp only [relationMatrix,Matrix.of_apply,Matrix.map_apply,multipleForm,castForms,
    ← coeff_map,map_mul,map_monomial,map_one]

theorem integral_grade_comparison [Finite σ] [Fintype ι] {g : ι → MvPolynomial σ ℤ}
    (hg : ∀ i, (g i).IsHomogeneous w) (k : ℕ) :
    gradeSize (Ideal.span (Set.range (castForms ℂ g))) k ≤
      gradeSize (Ideal.span (Set.range (castForms (ZMod 2) g))) k := by
  have t (K : Type) [Field K] : gradeSize (Ideal.span (Set.range (castForms K g))) k +
      ((relationMatrix g w k).map (Int.castRingHom K)).rank = Fintype.card (MonDeg σ k) := by
    rw [← cast_relationMatrix]
    exact grade_rank (fun i => (hg i).map (Int.castRingHom K)) k
  have u := t ℂ
  have v := t (ZMod 2)
  have p := rank_over_integers (relationMatrix g w k)
  omega
