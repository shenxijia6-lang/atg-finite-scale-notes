import ATG.ChartSeries

/-! Substitution of the two transpose images in every summand. The
inverse map includes u and v. The composites are checked on variables. -/
namespace ATG
open MvPolynomial Module Submodule
noncomputable section

variable {I E : Type} [Fintype I] {x y z : E → ℕ}
abbrev Family (I : Type) (x y z : E → ℕ) := ∀ i, Tri I (x i) (y i) (z i)
abbrev FullPoly (I : Type) (x y z : E → ℕ) := MvPolynomial (Variables I x y z) ℂ

def transposeEntry (t : Family I x y z) (p : AllSlots x y z) : UVPoly I :=
  Sum.elim (fun a => (t p.1).L (uVar I) a.1 a.2)
    (fun b => (t p.1).R (vVar I) b.1 b.2) p.2

def includeUV (I : Type) (x y z : E → ℕ) : UVPoly I →ₐ[ℂ] FullPoly I x y z :=
  rename (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl))

def substituteAll (t : Family I x y z) : FullPoly I x y z →ₐ[ℂ] UVPoly I :=
  aeval (Sum.elim (uVar I) (Sum.elim (vVar I) (transposeEntry t)))

def linearEq (t : Family I x y z) (p : AllSlots x y z) : FullPoly I x y z :=
  X (.inr (.inr p)) - includeUV I x y z (transposeEntry t p)

def sectionIdeal (t : Family I x y z) : PolyIdeal (Variables I x y z) ℂ :=
  zeroIdeal I x y z ⊔ Ideal.span (Set.range (linearEq t))

def contractedEntry (t : Family I x y z) (e : Entries x y) : UVPoly I :=
  ∑ k, (t e.1).L (uVar I) e.2.1 k * (t e.1).R (vVar I) k e.2.2

def contractedIdeal (t : Family I x y z) : Ideal (UVPoly I) :=
  Ideal.span (Set.range (contractedEntry t))

theorem transpose_linear (t : Family I x y z) (p : AllSlots x y z) :
    (transposeEntry t p).IsHomogeneous 1 := by
  change _ ∈ homogeneousSubmodule (I ⊕ I) ℂ 1
  rcases p with ⟨i,⟨a,b⟩|⟨a,b⟩⟩
  · exact form_mem (u := uVar I) (fun i => isHomogeneous_X ℂ _) _
  · exact form_mem (u := vVar I) (fun i => isHomogeneous_X ℂ _) _

theorem linearEq_degree (t : Family I x y z) (p : AllSlots x y z) :
    (linearEq t p).IsHomogeneous 1 :=
  (isHomogeneous_X ℂ _).sub (transpose_linear t p).rename_isHomogeneous

theorem section_closed (t : Family I x y z) : DegreeClosed (sectionIdeal t) :=
  closed_sup (zero_closed I x y z) (closed_span (w := fun _ => 1) (linearEq_degree t))

theorem substitute_uv (t : Family I x y z) :
    (substituteAll t).comp (includeUV I x y z) = AlgHom.id ℂ (UVPoly I) := by
  apply MvPolynomial.algHom_ext
  rintro (i|i) <;> simp [substituteAll,includeUV,uVar,vVar]

theorem substitute_equation (t : Family I x y z) (e : Entries x y) :
    substituteAll t (productEquation I x y z e) = contractedEntry t e := by
  simp only [productEquation,Matrix.mul_apply,matrixA,matrixB,Matrix.of_apply,
    substituteAll,map_sum,map_mul,aeval_X,Sum.elim_inr,transposeEntry,Sum.elim_inl,
    contractedEntry]

theorem substitute_linear (t : Family I x y z) (p : AllSlots x y z) :
    substituteAll t (linearEq t p) = 0 := by
  rw [linearEq,map_sub,← AlgHom.comp_apply,substitute_uv]
  simp [substituteAll]

theorem section_roundtrip (t : Family I x y z) :
    ((Ideal.Quotient.mkₐ ℂ (sectionIdeal t)).comp (includeUV I x y z)).comp
      (substituteAll t) = Ideal.Quotient.mkₐ ℂ (sectionIdeal t) := by
  apply MvPolynomial.algHom_ext
  rintro (i|i|p)
  · simp [includeUV,substituteAll,uVar]
  · simp [includeUV,substituteAll,vVar]
  · simp only [AlgHom.comp_apply,substituteAll,aeval_X,Sum.elim_inr]
    symm
    apply Ideal.Quotient.eq.mpr
    exact (show Ideal.span (Set.range (linearEq t)) ≤ sectionIdeal t from le_sup_right)
      (Ideal.subset_span (Set.mem_range_self p))

theorem substitute_kills (t : Family I x y z) :
    ∀ p ∈ sectionIdeal t,
      ((Ideal.Quotient.mkₐ ℂ (contractedIdeal t)).comp (substituteAll t)) p = 0 := by
  let F := (Ideal.Quotient.mkₐ ℂ (contractedIdeal t)).comp (substituteAll t)
  change sectionIdeal t ≤ RingHom.ker F
  rw [sectionIdeal,zero_presentation,sup_le_iff,Ideal.span_le,Ideal.span_le]
  constructor
  · rintro _ ⟨e,rfl⟩
    rw [SetLike.mem_coe,RingHom.mem_ker]
    unfold F
    rw [AlgHom.comp_apply,substitute_equation]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self e))
  · rintro _ ⟨p,rfl⟩
    rw [SetLike.mem_coe,RingHom.mem_ker]
    unfold F
    rw [AlgHom.comp_apply,substitute_linear,map_zero]

theorem include_kills (t : Family I x y z) :
    ∀ p ∈ contractedIdeal t,
      ((Ideal.Quotient.mkₐ ℂ (sectionIdeal t)).comp (includeUV I x y z)) p = 0 := by
  let F := (Ideal.Quotient.mkₐ ℂ (sectionIdeal t)).comp (includeUV I x y z)
  change contractedIdeal t ≤ RingHom.ker F
  apply Ideal.span_le.mpr
  rintro _ ⟨e,rfl⟩
  rw [SetLike.mem_coe,RingHom.mem_ker,← substitute_equation]
  have h : F.comp (substituteAll t) = Ideal.Quotient.mkₐ ℂ (sectionIdeal t) := section_roundtrip t
  rw [← AlgHom.comp_apply,h]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply (show zeroIdeal I x y z ≤ sectionIdeal t from le_sup_left)
  rw [zero_presentation]
  exact Ideal.subset_span (Set.mem_range_self e)

def eliminateMap (t : Family I x y z) : FullPoly I x y z ⧸ sectionIdeal t →ₐ[ℂ]
    UVPoly I ⧸ contractedIdeal t := Ideal.Quotient.liftₐ _ _ (substitute_kills t)

def restoreMap (t : Family I x y z) : UVPoly I ⧸ contractedIdeal t →ₐ[ℂ]
    FullPoly I x y z ⧸ sectionIdeal t := Ideal.Quotient.liftₐ _ _ (include_kills t)

def elimination (t : Family I x y z) : (FullPoly I x y z ⧸ sectionIdeal t) ≃ₐ[ℂ]
    (UVPoly I ⧸ contractedIdeal t) :=
  AlgEquiv.ofAlgHom (eliminateMap t) (restoreMap t) (by
    apply Ideal.Quotient.algHom_ext
    ext p
    change (Ideal.Quotient.mkₐ ℂ (contractedIdeal t))
      (((substituteAll t).comp (includeUV I x y z)) (X p)) = _
    rw [substitute_uv]
    rfl) (by
    apply Ideal.Quotient.algHom_ext
    exact section_roundtrip t)
