import ATG.GradedMatrix
import Mathlib.RingTheory.MvPolynomial.Ideal

namespace ATG
open Module MvPolynomial Submodule Finset
noncomputable section

variable {I F : Type} [Field F]

def intEquation [Fintype I] (T : I → I → I → ℤ) (k : I) : MvPolynomial (I ⊕ I) ℤ :=
  ∑ a, ∑ b, T a b k • (X (.inl a) * X (.inr b))

theorem int_quadratic [Fintype I] (T : I → I → I → ℤ) (k : I) :
    (intEquation T k).IsHomogeneous 2 := by
  change _ ∈ homogeneousSubmodule (I ⊕ I) ℤ 2
  apply Submodule.sum_mem; intro a _
  apply Submodule.sum_mem; intro b _
  apply Submodule.smul_mem
  exact (isHomogeneous_X ℤ (Sum.inl a)).mul (isHomogeneous_X ℤ (Sum.inr b))

theorem cast_equation [Fintype I] (F : Type) [Field F] (T : I → I → I → ℤ) (k : I) :
    castForms F (intEquation T) k =
      ∑ a, ∑ b, (T a b k : F) • (X (.inl a) * X (.inr b) : MvPolynomial (I ⊕ I) F) := by
  simp only [castForms,intEquation,MvPolynomial.smul_eq_C_mul,map_sum,map_mul,map_C,map_X]
  rfl

theorem cast_equation_complex [Fintype I] (T : I → I → I → ℤ) :
    castForms ℂ (intEquation T) = equation T (uVar I) (vVar I) :=
  funext (fun i => cast_equation ℂ T i)

def mixedIdeal (I F : Type) [Field F] : PolyIdeal (I ⊕ I) F :=
  Ideal.span (Set.range fun i : I =>
    (X (.inl i) * X (.inr i) : MvPolynomial (I ⊕ I) F))

theorem cast_equation_two [Fintype I] [DecidableEq I] {T : I → I → I → ℤ} (ht : ModDiag T) :
    castForms (ZMod 2) (intEquation T) =
      fun i => (X (.inl i) * X (.inr i) : MvPolynomial (I ⊕ I) (ZMod 2)) := by
  funext i
  have e (a b : I) : (T a b i : ZMod 2) = if a = i ∧ b = i then 1 else 0 := by
    simpa [diag3] using (ZMod.intCast_eq_intCast_iff _ _ 2).mpr (ht a b i)
  rw [cast_equation]
  simp [e,ite_and,ite_smul,Finset.sum_ite_irrel]

theorem output_grade_le [Fintype I] [DecidableEq I] {T : I → I → I → ℤ}
    (ht : ModDiag T) (k : ℕ) :
    gradeSize (outIdeal T) k ≤ gradeSize (mixedIdeal I (ZMod 2)) k := by
  have h := integral_grade_comparison (int_quadratic T) k
  rw [cast_equation_complex,cast_equation_two ht] at h
  exact h

def mixedPower (i : I) : (I ⊕ I) →₀ ℕ :=
  Finsupp.single (.inl i) 1 + Finsupp.single (.inr i) 1

def purePower (d : (I ⊕ I) →₀ ℕ) : Prop :=
  ∀ i : I, d (.inl i) = 0 ∨ d (.inr i) = 0

theorem mixed_power_iff (d : (I ⊕ I) →₀ ℕ) :
    (∃ i, mixedPower i ≤ d) ↔ ¬ purePower d := by
  classical
  constructor
  · rintro ⟨i,h⟩ p
    have u := h (.inl i)
    have v := h (.inr i)
    simp [mixedPower] at u v
    rcases p i with e|e <;> omega
  · intro h
    unfold purePower at h
    push Not at h
    obtain ⟨i,l,r⟩ := h
    refine ⟨i,?_⟩
    intro x
    rcases x with j|j
    · by_cases p : j = i
      · subst j; simp [mixedPower]; omega
      · simp [mixedPower,p]
    · by_cases p : j = i
      · subst j; simp [mixedPower]; omega
      · simp [mixedPower,p]

theorem mixed_member (f : MvPolynomial (I ⊕ I) F) :
    f ∈ mixedIdeal I F ↔ ∀ d ∈ f.support, ¬ purePower d := by
  have e : mixedIdeal I F = Ideal.span ((fun d => monomial d (1:F)) ''
      Set.range (mixedPower (I := I))) := by
    unfold mixedIdeal
    rw [← Set.range_comp]
    congr 2
    funext i
    change X (.inl i) * X (.inr i) = monomial (mixedPower i) (1:F)
    simp only [mixedPower,X,monomial_mul,one_mul]
  rw [e,mem_ideal_span_monomial_image]
  simp only [Set.exists_range_iff,mixed_power_iff]

abbrev PureDeg (I : Type) (k : ℕ) :=
  {d : (I ⊕ I) →₀ ℕ // d.degree = k ∧ purePower d}

abbrev pureDegFinite (I : Type) [Finite I] (k : ℕ) : Fintype (PureDeg I k) :=
  ((Finsupp.finite_of_degree_eq (σ := I ⊕ I) k).subset (show
    {d : (I ⊕ I) →₀ ℕ | d.degree=k ∧ purePower d} ⊆ _ from fun _ h => h.1)).fintype

attribute [local instance] pureDegFinite

def pureCoordinates (I F : Type) [Field F] (k : ℕ) :
    MvPolynomial (I ⊕ I) F →ₗ[F] (PureDeg I k → F) where
  toFun f d := coeff d.val f
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

theorem mixed_dimension (I F : Type) [Finite I] [Field F] (k : ℕ) :
    gradeSize (mixedIdeal I F) k = Fintype.card (PureDeg I k) := by
  classical
  let H := homogeneousSubmodule (I ⊕ I) F k
  let f := pureCoordinates I F k
  letI : Module.Finite F H := layer_finite F k
  have full : H.map f = ⊤ := by
    apply eq_top_iff.mpr
    rw [← (Pi.basisFun F (PureDeg I k)).span_eq]
    apply span_le.mpr
    rintro _ ⟨d,rfl⟩
    refine ⟨monomial d.val 1,isHomogeneous_monomial 1 d.property.1,?_⟩
    funext i
    simp [f,pureCoordinates,coeff_monomial,Pi.single_apply,Subtype.ext_iff,eq_comm]
  have ker : H ⊓ LinearMap.ker f = homogeneousRelations (mixedIdeal I F) k := by
    ext p
    constructor
    · rintro ⟨hp,e⟩
      refine ⟨hp,(mixed_member p).mpr ?_⟩
      intro d hd pure
      have deg : d.degree = k := by
        by_contra t
        exact (MvPolynomial.mem_support_iff.mp hd) ((show p.IsHomogeneous k from hp).coeff_eq_zero t)
      exact (MvPolynomial.mem_support_iff.mp hd)
        (congrFun (LinearMap.mem_ker.mp e) ⟨d,deg,pure⟩)
    · rintro ⟨hp,mem⟩
      refine ⟨hp,LinearMap.mem_ker.mpr ?_⟩
      funext d
      by_contra e
      exact (mixed_member p).mp mem d.val (MvPolynomial.mem_support_iff.mpr e) d.property.2
  have dim := cut_dimension H f
  rw [full,ker,finrank_top,finrank_pi] at dim
  exact Nat.add_right_cancel ((grade_dimension (mixedIdeal I F) k).trans dim.symm)
