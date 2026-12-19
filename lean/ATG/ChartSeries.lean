import ATG.OpenChart

namespace ATG
open MvPolynomial Module Submodule
noncomputable section
variable {E I : Type} {X Y Z J : E → ℕ} {s : ℝ}

def productEquation (I : Type) (X Y Z : E → ℕ) (u : Entries X Y) :
    MvPolynomial (Variables I X Y Z) ℂ :=
  let v : Variables I X Y Z → MvPolynomial _ ℂ := MvPolynomial.X
  (matrixA v u.1 * matrixB v u.1) u.2.1 u.2.2

theorem zero_presentation (I : Type) (X Y Z : E → ℕ) :
    zeroIdeal I X Y Z = Ideal.span (Set.range (productEquation I X Y Z)) := by
  unfold zeroIdeal
  apply congrArg Ideal.span
  ext f
  constructor
  · rintro ⟨i,a,b,rfl⟩; exact ⟨⟨i,a,b⟩,rfl⟩
  · rintro ⟨⟨i,a,b⟩,rfl⟩; exact ⟨i,a,b,rfl⟩

theorem product_equation_rename (I : Type) (X Y Z : E → ℕ) (u : Entries X Y) :
    productEquation I X Y Z u =
    rename Sum.inr (rename Sum.inr (productEntry X Y Z u)) := by
  simp only [productEquation,matrixA,matrixB,Matrix.mul_apply,Matrix.of_apply,
    productEntry,map_sum,map_mul,rename_X]

theorem zero_closed (I : Type) (X Y Z : E → ℕ) : DegreeClosed (zeroIdeal I X Y Z) := by
  rw [zero_presentation]
  apply closed_span (w := fun _ => 2)
  intro u
  rw [product_equation_rename]
  exact (product_quadratic X Y Z u).rename_isHomogeneous.rename_isHomogeneous

theorem zero_extension (I : Type) (X Y Z : E → ℕ) :
    zeroIdeal I X Y Z = extendIdeal I (extendIdeal I (baseIdeal X Y Z)) := by
  rw [zero_presentation,extendIdeal,extendIdeal,baseIdeal,Ideal.map_span,Ideal.map_span,
    ← Set.range_comp,← Set.range_comp]
  exact congrArg (fun f => Ideal.span (Set.range f)) (funext (product_equation_rename I X Y Z))

variable [Fintype E]

theorem independent_monomials {D K : Type} [CommRing K] [Algebra ℂ K]
    {g : D → K} (hg : AlgebraicIndependent ℂ g) :
    LinearIndependent ℂ (fun d : D →₀ ℕ => aeval (R := ℂ) g (monomial d 1)) := by
  have h := algebraicIndependent_iff_injective_aeval.mp hg
  have ind := (basisMonomials D ℂ).linearIndependent
  rw [coe_basisMonomials] at ind
  exact ind.map' (aeval (R := ℂ) g).toLinearMap (LinearMap.ker_eq_bot.mpr h)

theorem chart_monomials (Y : E → ℕ) (hx : ∀ i, J i ≤ X i) (hz : ∀ i, J i ≤ Z i) :
    let g := classVar (baseIdeal X Y Z) ∘ slotChoice Y hx hz
    LinearIndependent ℂ (fun d : AllFree X Y Z J →₀ ℕ => aeval (R := ℂ) g (monomial d 1)) := by
  exact independent_monomials (chart_independent Y hx hz)

theorem chart_grade_lower (Y : E → ℕ) (hx : ∀ i, J i ≤ X i) (hz : ∀ i, J i ≤ Z i)
    (n : ℕ) :
    gradeSize (⊥ : PolyIdeal (AllFree X Y Z J) ℂ) n ≤ gradeSize (baseIdeal X Y Z) n := by
  let f := slotChoice Y hx hz
  let q := Ideal.Quotient.mkₐ ℂ (baseIdeal X Y Z)
  let g := classVar (baseIdeal X Y Z) ∘ f
  let L := homogeneousSubmodule (AllFree X Y Z J) ℂ n
  have e : aeval (R := ℂ) g = q.comp (rename f) := by ext; simp [g,classVar,q]
  have ind : Function.Injective (aeval (R := ℂ) g) :=
    algebraicIndependent_iff_injective_aeval.mp (chart_independent Y hx hz)
  have h : L.map (aeval (R := ℂ) g).toLinearMap ≤ gradeLayer (baseIdeal X Y Z) n := by
    rintro _ ⟨p,hp,rfl⟩
    refine ⟨rename f p,(show p.IsHomogeneous n from hp).rename_isHomogeneous,?_⟩
    rw [e]; rfl
  haveI := gradeLayer_finite (baseIdeal X Y Z) n
  have rank := LinearMap.finrank_range_of_inj
    (show Function.Injective ((aeval (R := ℂ) g).toLinearMap.domRestrict L) from
      fun _ _ e => Subtype.ext (ind e))
  rw [LinearMap.range_domRestrict] at rank
  apply le_trans _ (Submodule.finrank_mono h)
  rw [rank]
  exact Nat.le.intro (grade_dimension _ _)

theorem chart_grade_series (Y : E → ℕ) (hx : ∀ i, J i ≤ X i) (hz : ∀ i, J i ≤ Z i)
    (hs : 0 < s) (hs' : s < 1) :
    ((1-s)⁻¹)^Fintype.card (AllFree X Y Z J) ≤ gradeSeries (baseIdeal X Y Z) s := by
  rw [← free_grade_series _ ℂ hs hs']
  exact (grade_summable _ hs hs').tsum_le_tsum
    (fun k => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (chart_grade_lower Y hx hz k)) (by positivity))
    (grade_summable _ hs hs')

theorem zero_extension_series (I : Type) [Fintype I] (X Y Z : E → ℕ)
    (hs : 0 < s) (hs' : s < 1) :
    gradeSeries (zeroIdeal I X Y Z) s =
      ((1-s)⁻¹)^(2*Fintype.card I) * gradeSeries (baseIdeal X Y Z) s := by
  rw [zero_extension,extension_series _ _ hs hs',extension_series _ _ hs hs',
    ← mul_assoc,← pow_add,two_mul]
