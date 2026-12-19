import ATG.GradeBridge
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Adjoining new independent variables, with the old and new
multi-indices recorded separately. -/
namespace ATG
open MvPolynomial Finset Submodule Module
noncomputable section

variable {U σ F : Type} [Field F] {n : ℕ}
attribute [local instance] monDegFinite

def extendIdeal (U : Type) (J : PolyIdeal σ F) : PolyIdeal (U ⊕ σ) F :=
  Ideal.map (rename Sum.inr) J

theorem coeff_split (p : MvPolynomial (U ⊕ σ) F) (d : U →₀ ℕ) (a : σ →₀ ℕ) :
    coeff a (coeff d (sumAlgEquiv F U σ p)) = coeff (d.sumElim a) p := by
  simp [sumAlgEquiv,coeff,AddMonoidAlgebra.curryAlgEquiv,AddMonoidAlgebra.curryRingEquiv,
    AddMonoidAlgebra.curryAddEquiv]

theorem split_rename (U : Type) (p : MvPolynomial σ F) :
    sumAlgEquiv F U σ (rename Sum.inr p) = C p := by
  exact DFunLike.congr_fun (sumAlgEquiv_comp_rename_inr F U σ) p

theorem extend_member (J : PolyIdeal σ F) (p : MvPolynomial (U ⊕ σ) F) :
    p ∈ extendIdeal U J ↔ ∀ d, coeff d (sumAlgEquiv F U σ p) ∈ J := by
  let E := sumAlgEquiv F U σ
  constructor
  · intro h d
    suffices t : ∀ g : MvPolynomial (U ⊕ σ) F, coeff d (E (g*p)) ∈ J by
      simpa [E] using t 1
    change p ∈ Ideal.span ((rename Sum.inr) '' (J : Set (MvPolynomial σ F))) at h
    unfold Ideal.span at h
    induction h using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy =>
      intro g
      rw [mul_add,map_add,coeff_add]
      exact J.add_mem (hx g) (hy g)
    | smul a x _ ih =>
      intro g
      rw [smul_eq_mul,← mul_assoc]
      exact ih (g*a)
    | mem x hx =>
      obtain ⟨f,hf,rfl⟩ := hx
      intro g
      unfold E
      rw [mul_comm,map_mul,split_rename,coeff_C_mul]
      exact Ideal.mul_mem_right _ _ hf
  · intro h
    change ∀ d, coeff d (E p) ∈ J at h
    have t := congrArg E.symm (E p).as_sum
    rw [E.symm_apply_apply,map_sum] at t
    rw [t]
    apply Submodule.sum_mem; intro d _
    have e (a : MvPolynomial σ F) : E.symm (C a) = rename Sum.inr a :=
      E.symm_apply_eq.mpr (split_rename U a).symm
    rw [show monomial d (coeff d (E p)) =
      C (coeff d (E p)) * monomial d 1 by rw [C_mul_monomial,mul_one],map_mul,e]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (h d))

variable [Fintype U] [Fintype σ]

theorem split_degree_sum (d : U →₀ ℕ) (a : σ →₀ ℕ) :
    (d.sumElim a).degree = d.degree + a.degree := by
  simp only [Finsupp.degree_eq_sum,Fintype.sum_sum_type,Finsupp.sumElim_inl,
    Finsupp.sumElim_inr]

theorem split_homogeneous {p : MvPolynomial (U ⊕ σ) F} (hp : p.IsHomogeneous n) (d : U →₀ ℕ) :
    (coeff d (sumAlgEquiv F U σ p)).IsHomogeneous (n-d.degree) ∧
    (n < d.degree → coeff d (sumAlgEquiv F U σ p) = 0) := by
  have deg (a : σ →₀ ℕ) (h : coeff a (coeff d (sumAlgEquiv F U σ p)) ≠ 0) :
      d.degree + a.degree = n := by
    rw [coeff_split] at h
    rw [← split_degree_sum,Finsupp.degree_eq_weight_one]
    exact hp h
  constructor
  · intro a h
    suffices t : a.degree = n-d.degree by rw [Finsupp.degree_eq_weight_one] at t; exact t
    have := deg a h
    omega
  · intro t
    apply MvPolynomial.ext; intro a
    rw [coeff_zero]
    by_contra h
    have := deg a h
    omega

theorem assemble_homogeneous (d : U →₀ ℕ) {p : MvPolynomial σ F}
    (hp : p.IsHomogeneous (n-d.degree)) (hd : d.degree ≤ n) :
    ((sumAlgEquiv F U σ).symm (monomial d p)).IsHomogeneous n := by
  classical
  intro e he
  obtain ⟨⟨d',a⟩,rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective e
  rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_apply] at he ⊢
  rw [← coeff_split,AlgEquiv.apply_symm_apply,coeff_monomial] at he
  simp only at he
  split at he
  next h =>
    subst d'
    have r : a.degree = n-d.degree := by rw [Finsupp.degree_eq_weight_one]; exact hp he
    suffices t : (d.sumElim a).degree = n by rw [Finsupp.degree_eq_weight_one] at t; exact t
    rw [split_degree_sum,r]
    omega
  next => simp at he

abbrev SplitIndex (U : Type) (n : ℕ) := Σ k : Fin (n+1), MonDeg U k.val

def partAt (J : PolyIdeal σ F) (n : ℕ) (i : SplitIndex U n) :
    Submodule F (MvPolynomial σ F ⧸ J) := gradeLayer J (n-i.1.val)

def separate (U : Type) [Fintype U] (J : PolyIdeal σ F) (n : ℕ) :
    ↥(homogeneousSubmodule (U ⊕ σ) F n) →ₗ[F]
      (∀ i : SplitIndex U n, ↥(partAt J n i)) where
  toFun p i :=
    let d := i.2.val
    let a := coeff d (sumAlgEquiv F U σ p.val)
    ⟨Ideal.Quotient.mkₐ F J a,a,by
      change a ∈ homogeneousSubmodule σ F (n-i.1.val)
      rw [← i.2.property]
      exact (split_homogeneous (p := p.val) (n := n) p.property d).1,rfl⟩
  map_add' p q := by ext i; simp
  map_smul' c p := by ext i; simp

omit [Fintype U] in
theorem split_injective (U : Type) (n : ℕ) :
    Function.Injective (fun i : SplitIndex U n => i.2.val) := by
  rintro ⟨k,x,hx⟩ ⟨l,y,hy⟩ h
  change x = y at h
  subst y
  have e : k = l := Fin.ext (hx.symm.trans hy)
  subst l; rfl

theorem separate_surj (U : Type) [Fintype U] (J : PolyIdeal σ F) (n : ℕ) :
    Function.Surjective (separate U J n) := by
  classical
  let E := sumAlgEquiv F U σ
  intro a
  choose p hp hq using fun i => (a i).property
  let L := ∑ i : SplitIndex U n, monomial i.2.val (p i)
  have h : E.symm L ∈ homogeneousSubmodule (U ⊕ σ) F n := by
    unfold L
    rw [map_sum]
    apply Submodule.sum_mem
    intro i _
    exact assemble_homogeneous i.2.val (by rw [i.2.property]; exact hp i)
      (by rw [i.2.property]; exact Nat.le_of_lt_succ i.1.isLt)
  refine ⟨⟨E.symm L,h⟩,?_⟩
  funext i
  apply Subtype.ext
  change (Ideal.Quotient.mkₐ F J) (coeff i.2.val (E (E.symm L))) = (a i).val
  rw [AlgEquiv.apply_symm_apply]
  unfold L
  rw [coeff_sum,sum_eq_single i]
  · rw [coeff_monomial,if_pos rfl]; exact hq i
  · intro j _ hj
    rw [coeff_monomial,if_neg (show j.2.val ≠ i.2.val from fun e => hj (split_injective U n e))]
  · simp

theorem separate_kernel (U : Type) [Fintype U] (J : PolyIdeal σ F) (n : ℕ) :
    LinearMap.ker (separate U J n) =
    LinearMap.ker ((Ideal.Quotient.mkₐ F (extendIdeal U J)).toLinearMap.domRestrict
      (homogeneousSubmodule (U ⊕ σ) F n)) := by
  ext p
  simp only [LinearMap.mem_ker]
  change separate U J n p = 0 ↔ Ideal.Quotient.mk (extendIdeal U J) p.val = 0
  rw [Ideal.Quotient.eq_zero_iff_mem,extend_member]
  constructor
  · intro h d
    rcases le_or_gt d.degree n with t|t
    · let i : SplitIndex U n := ⟨⟨d.degree,Nat.lt_succ_of_le t⟩,d,rfl⟩
      exact Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val (congrFun h i))
    · rw [(split_homogeneous (p := p.val) (n := n) p.property d).2 t]
      exact J.zero_mem
  · intro h
    funext i
    apply Subtype.ext
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h _)

theorem extension_dimension (U : Type) [Fintype U] (J : PolyIdeal σ F) (n : ℕ) :
    gradeSize (extendIdeal U J) n =
      ∑ k ∈ range (n+1), Fintype.card (MonDeg U k) * gradeSize J (n-k) := by
  let H := homogeneousSubmodule (U ⊕ σ) F n
  let f := (Ideal.Quotient.mkₐ F (extendIdeal U J)).toLinearMap.domRestrict H
  letI : Module.Finite F H := layer_finite F n
  letI : ∀ i : SplitIndex U n, Module.Finite F (partAt J n i) :=
    fun i => gradeLayer_finite J _
  have e := f.finrank_range_add_finrank_ker.trans
    (separate U J n).finrank_range_add_finrank_ker.symm
  rw [separate_kernel,LinearMap.range_eq_top.mpr (separate_surj U J n),finrank_top] at e
  have u := Nat.add_right_cancel e
  unfold f at u
  rw [LinearMap.range_domRestrict,finrank_pi_fintype,Fintype.sum_sigma] at u
  rw [← Fin.sum_univ_eq_sum_range (fun k => Fintype.card (MonDeg U k) * gradeSize J (n-k))]
  apply u.trans
  apply sum_congr rfl; intro k _
  change (∑ _i : MonDeg U k.val, gradeSize J (n-k.val)) = _
  rw [sum_const,card_univ,smul_eq_mul]

theorem extension_series (U : Type) [Fintype U] (J : PolyIdeal σ F) {s : ℝ}
    (hs : 0 < s) (hs' : s < 1) :
    gradeSeries (extendIdeal U J) s = ((1-s)⁻¹)^Fintype.card U * gradeSeries J s := by
  have c (k : ℕ) : gradeSize (⊥ : PolyIdeal U F) k = Fintype.card (MonDeg U k) := by
    have h := grade_dimension (⊥ : PolyIdeal U F) k
    have e : homogeneousRelations (⊥ : PolyIdeal U F) k = ⊥ := by
      ext; simp [homogeneousRelations]
    rwa [e,finrank_bot,add_zero,full_dimension] at h
  rw [← free_grade_series U F hs hs']
  unfold gradeSeries
  have norms {τ : Type} [Fintype τ] (L : PolyIdeal τ F) :
      Summable (fun n => ‖(gradeSize L n:ℝ)*s^n‖) := by
    apply (grade_summable L hs hs').congr
    intro n
    exact (Real.norm_of_nonneg (by positivity)).symm
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
    (norms (⊥ : PolyIdeal U F)) (norms J)]
  apply tsum_congr; intro n
  rw [extension_dimension,Nat.cast_sum,sum_mul]
  apply sum_congr rfl; intro k hk
  rw [Nat.cast_mul,c]
  have e : s^n = s^k * s^(n-k) := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))]
  rw [e]
  ring
