import ATG.Series

/-! Graded pieces are images of the ordinary homogeneous submodules.
No regularity of the equations is assumed. -/
namespace ATG
open Module MvPolynomial Submodule Finset
noncomputable section

variable {F σ : Type} [Field F] {n : ℕ}

abbrev MonDeg (σ : Type) (n : ℕ) := {d : σ →₀ ℕ // d.degree = n}
abbrev monDegFinite (σ : Type) [Finite σ] (n : ℕ) : Fintype (MonDeg σ n) :=
  (Finsupp.finite_of_degree_eq n).fintype
attribute [local instance] monDegFinite

abbrev PolyIdeal (σ F : Type) [Field F] := Ideal (MvPolynomial σ F)

def homogeneousRelations (J : PolyIdeal σ F) (n : ℕ) :=
  homogeneousSubmodule σ F n ⊓ J.restrictScalars F

def gradeLayer (J : PolyIdeal σ F) (n : ℕ) :=
  (homogeneousSubmodule σ F n).map (Ideal.Quotient.mkₐ F J).toLinearMap

def gradeSize (J : PolyIdeal σ F) (n : ℕ) := finrank F (gradeLayer J n)
def gradeSeries (J : PolyIdeal σ F) (s : ℝ) := ∑' n, (gradeSize J n:ℝ)*s^n

def gradeCoordinates (σ F : Type) [Field F] (n : ℕ) :
    MvPolynomial σ F →ₗ[F] (MonDeg σ n → F) where
  toFun f d := coeff d.val f
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

theorem layer_finite [Finite σ] (F : Type) [Field F] (n : ℕ) :
    Module.Finite F (homogeneousSubmodule σ F n) :=
  Module.Finite.of_fg (homogeneousSubmodule_fg ..)

theorem cut_dimension {V W : Type} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (L : Submodule F V) [Module.Finite F L]
    (f : V →ₗ[F] W) :
    finrank F (L.map f) + finrank F ↥(L ⊓ LinearMap.ker f) = finrank F L := by
  have u := (f.domRestrict L).finrank_range_add_finrank_ker
  have e : (LinearMap.ker (f.domRestrict L)).map L.subtype = L ⊓ LinearMap.ker f := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hy)⟩
    · rintro ⟨hx,hq⟩
      exact ⟨⟨x,hx⟩,LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hq),rfl⟩
  rwa [LinearMap.range_domRestrict,← Submodule.finrank_map_subtype_eq L,e] at u

theorem grade_dimension [Finite σ] (J : PolyIdeal σ F) (n : ℕ) :
    gradeSize J n + finrank F (homogeneousRelations J n) =
      finrank F (homogeneousSubmodule σ F n) := by
  letI := layer_finite (σ := σ) F n
  have e : LinearMap.ker (Ideal.Quotient.mkₐ F J).toLinearMap = J.restrictScalars F := by
    ext f
    exact LinearMap.mem_ker.trans Ideal.Quotient.eq_zero_iff_mem
  rw [gradeSize,gradeLayer,homogeneousRelations,← e]
  exact cut_dimension _ _

theorem gradeCoordinates_injective (L : Submodule F (MvPolynomial σ F))
    (hL : L ≤ homogeneousSubmodule σ F n) :
    Function.Injective ((gradeCoordinates σ F n).domRestrict L) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨p,hp⟩ e
  apply Subtype.ext
  apply MvPolynomial.ext
  intro d
  by_cases h : d.degree = n
  · rw [Submodule.coe_zero,coeff_zero]
    exact congrFun e ⟨d,h⟩
  · have m : p.IsHomogeneous n := hL hp
    rw [Submodule.coe_zero,coeff_zero]
    exact m.coeff_eq_zero h

theorem gradeCoordinates_full [Finite σ] (F : Type) [Field F] (n : ℕ) :
    (homogeneousSubmodule σ F n).map (gradeCoordinates σ F n) = ⊤ := by
  classical
  apply eq_top_iff.mpr
  rw [← (Pi.basisFun F (MonDeg σ n)).span_eq]
  apply span_le.mpr
  rintro _ ⟨d,rfl⟩
  refine ⟨monomial d.val 1,isHomogeneous_monomial 1 d.property,?_⟩
  funext i
  simp [gradeCoordinates,coeff_monomial,Pi.single_apply,Subtype.ext_iff,eq_comm]

theorem full_dimension [Finite σ] (F : Type) [Field F] (n : ℕ) :
    finrank F (homogeneousSubmodule σ F n) = Fintype.card (MonDeg σ n) := by
  have h := LinearMap.finrank_range_of_inj
    (gradeCoordinates_injective (homogeneousSubmodule σ F n) le_rfl)
  rw [LinearMap.range_domRestrict,gradeCoordinates_full,finrank_top,finrank_pi] at h
  exact h.symm

theorem grade_le [Finite σ] (J : PolyIdeal σ F) (n : ℕ) :
    gradeSize J n ≤ Fintype.card (MonDeg σ n) := by
  rw [← full_dimension F]
  exact Nat.le.intro (grade_dimension J n)

theorem grade_summable [Finite σ] (J : PolyIdeal σ F) {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    Summable (fun n => (gradeSize J n:ℝ)*s^n) := by
  classical
  letI := Fintype.ofFinite σ
  apply summable_of_sum_range_le (fun _ => by positivity)
    (c := ((1-s)⁻¹)^Fintype.card σ/(1-s))
  intro n
  rw [le_div_iff₀' (sub_pos.mpr hs')]
  apply le_trans _ (free_upper σ hs.le hs' n)
  apply mul_le_mul_of_nonneg_left _ (sub_pos.mpr hs').le
  apply discount_mono hs.le
  intro k hk
  let A := {d : σ → Fin (n+1) // freeWt d ≤ k}
  let f : MonDeg σ k → A := fun d =>
    ⟨fun i => ⟨d.val i,Nat.lt_succ_of_le ((Finsupp.le_degree i _).trans
      (d.property.le.trans hk.le))⟩,by
      change ∑ i, d.val i ≤ k
      rw [← Finsupp.degree_eq_sum,d.property]⟩
  have inj : Function.Injective f := by
    intro x y h
    apply Subtype.ext; ext i
    exact congrArg (fun z : A => (z.val i).val) h
  unfold countLe
  rw [← Fintype.card_subtype]
  exact Nat.cast_le.mpr ((grade_le J k).trans (Fintype.card_le_of_injective f inj))

def DegreeClosed (J : PolyIdeal σ F) : Prop :=
  ∀ p ∈ J, ∀ n : ℕ, homogeneousComponent n p ∈ J

theorem component_multiple {f : MvPolynomial σ F} {w : ℕ}
    (hf : f ∈ homogeneousSubmodule σ F w) (p : MvPolynomial σ F) (k : ℕ)
    (S : Submodule F (MvPolynomial σ F))
    (h : ∀ j, j+w=k → ∀ g ∈ homogeneousSubmodule σ F j, g*f ∈ S) :
    homogeneousComponent k (p*f) ∈ S := by
  rw [← sum_homogeneousComponent p,Finset.sum_mul,map_sum]
  apply Submodule.sum_mem; intro j _
  have e := homogeneousSubmodule_mul j w
    (Submodule.mul_mem_mul (homogeneousComponent_mem j p) hf)
  rw [homogeneousComponent_of_mem e]
  split
  next a => exact h _ a.symm _ (homogeneousComponent_mem ..)
  next => exact S.zero_mem

theorem component_span {ι : Type} {f : ι → MvPolynomial σ F} {w : ι → ℕ}
    (hf : ∀ i, f i ∈ homogeneousSubmodule σ F (w i)) {p : MvPolynomial σ F}
    (hp : p ∈ Ideal.span (Set.range f)) (k : ℕ) (S : Submodule F (MvPolynomial σ F))
    (h : ∀ i j, j+w i=k → ∀ g ∈ homogeneousSubmodule σ F j, g*f i ∈ S) :
    homogeneousComponent k p ∈ S := by
  suffices u : ∀ g : MvPolynomial σ F, homogeneousComponent k (g*p) ∈ S by
    simpa using u 1
  unfold Ideal.span at hp
  induction hp using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy =>
    intro g
    rw [mul_add,map_add]
    exact S.add_mem (hx g) (hy g)
  | smul a x _ ih =>
    intro g
    rw [smul_eq_mul,← mul_assoc]
    exact ih (g*a)
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    intro g
    exact component_multiple (hf i) g k S (h i)

theorem closed_span {ι : Type} {f : ι → MvPolynomial σ F} {w : ι → ℕ}
    (hf : ∀ i, f i ∈ homogeneousSubmodule σ F (w i)) :
    DegreeClosed (Ideal.span (Set.range f)) := by
  intro p hp k
  exact component_span hf hp k ((Ideal.span (Set.range f)).restrictScalars F)
    (fun i _ _ g _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i)))

theorem closed_sup {J K : PolyIdeal σ F} (hJ : DegreeClosed J) (hK : DegreeClosed K) :
    DegreeClosed (J ⊔ K) := by
  intro p hp k
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hp
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_,hJ _ hu k,_,hK _ hv k,rfl⟩
