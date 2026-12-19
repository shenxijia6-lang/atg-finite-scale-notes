import ATG.HilbertUpper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The ring D_out and its quadratic generators. Taking homogeneous
components controls the degrees of multipliers after eliminating X and Y. -/
namespace ATG
open MvPolynomial Finset Submodule
noncomputable section
variable {I P K : Type} [Fintype I] [CommRing K] [Algebra ℂ K]
  {u v : I → K} {r : P → K} {T : I → I → I → ℤ}

abbrev UVPoly (I : Type) := MvPolynomial (I ⊕ I) ℂ

def uVar (I : Type) (i : I) : UVPoly I := X (.inl i)
def vVar (I : Type) (i : I) : UVPoly I := X (.inr i)

def outIdeal (T : I → I → I → ℤ) : Ideal (UVPoly I) :=
  Ideal.span (Set.range (equation T (uVar I) (vVar I)))

abbrev OutputRing (T : I → I → I → ℤ) := UVPoly I ⧸ outIdeal T

def outMap (T : I → I → I → ℤ) : UVPoly I →ₐ[ℂ] OutputRing T :=
  Ideal.Quotient.mkₐ ℂ (outIdeal T)

def substUV (u v : I → K) : UVPoly I →ₐ[ℂ] K := aeval (Sum.elim u v)

omit [Fintype I] in
theorem subst_u (u v : I → K) (i : I) : substUV u v (uVar I i) = u i := by
  simp [substUV,uVar]

omit [Fintype I] in
theorem subst_v (u v : I → K) (i : I) : substUV u v (vVar I i) = v i := by
  simp [substUV,vVar]

theorem map_equation (f : UVPoly I →ₐ[ℂ] K) (T : I → I → I → ℤ) (i : I) :
    f (equation T (uVar I) (vVar I) i) = equation T (f ∘ uVar I) (f ∘ vVar I) i := by
  simp only [equation,Function.comp_apply,map_sum,map_smul,map_mul]

theorem output_vanish (T : I → I → I → ℤ) (i : I) :
    equation T (outMap T ∘ uVar I) (outMap T ∘ vVar I) i = 0 := by
  rw [← map_equation]
  change Ideal.Quotient.mk (outIdeal T) _ = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_range_self i)

theorem quadratic (T : I → I → I → ℤ) (i : I) :
    equation T (uVar I) (vVar I) i ∈ homogeneousSubmodule (I ⊕ I) ℂ 2 := by
  apply Submodule.sum_mem
  intro a _
  apply Submodule.sum_mem
  intro b _
  apply Submodule.smul_mem
  exact (isHomogeneous_X ℂ (Sum.inl a)).mul (isHomogeneous_X ℂ (Sum.inr b))

omit [Fintype I] in
theorem eval_homogeneous {f : UVPoly I} {k : ℕ}
    (hf : f ∈ homogeneousSubmodule (I ⊕ I) ℂ k) (u v : I → K) (r : P → K) :
    substUV u v f ∈ linSpace u v r ^ k := by
  have h : (homogeneousSubmodule (I ⊕ I) ℂ 1).map (substUV u v).toLinearMap ≤
      linSpace u v r := by
    rw [homogeneousSubmodule_one_eq_span_X,Submodule.map_span,span_le]
    rintro _ ⟨_,⟨i|i,rfl⟩,rfl⟩
    · change substUV u v (uVar I i) ∈ _
      rw [subst_u]
      exact lin_u _ _ _ _
    · change substUV u v (vVar I i) ∈ _
      rw [subst_v]
      exact lin_v _ _ _ _
  have g := pow_le_pow_left' h k
  rw [← Submodule.map_pow,homogeneousSubmodule_one_pow] at g
  exact g (Submodule.mem_map.mpr ⟨f,hf,rfl⟩)

theorem eval_component
    (eqn : ∀ i, equation T u v i ∈ relSpace r * linSpace u v r)
    {f : UVPoly I} (hf : f ∈ outIdeal T) (k : ℕ) :
    substUV u v (homogeneousComponent k f) ∈ relations (linSpace u v r) (relSpace r) k := by
  let L := linSpace u v r
  let W := relSpace r
  suffices h : ∀ g : UVPoly I,
      substUV u v (homogeneousComponent k (g*f)) ∈ relations L W k by
    simpa only [one_mul] using h 1
  unfold outIdeal Ideal.span at hf
  induction hf using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy =>
    intro g
    rw [mul_add,map_add,map_add]
    exact (relations L W k).add_mem (hx g) (hy g)
  | smul a x _ ih =>
    intro g
    rw [smul_eq_mul,← mul_assoc]
    exact ih (g*a)
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    intro g
    rw [← sum_homogeneousComponent g,Finset.sum_mul,map_sum,map_sum]
    apply Submodule.sum_mem
    intro j _
    have h := homogeneousSubmodule_mul j 2
      (Submodule.mul_mem_mul (homogeneousComponent_mem j g) (quadratic T i))
    rw [homogeneousComponent_of_mem h]
    split
    next e =>
      subst k
      have a : substUV u v (equation T (uVar I) (vVar I) i) ∈ W * L := by
        simpa only [equation,map_sum,map_smul,map_mul,subst_u,subst_v] using eqn i
      have z := Submodule.mul_mem_mul (eval_homogeneous (homogeneousComponent_mem j g) u v r) a
      rw [mul_left_comm,← pow_succ] at z
      rw [map_mul,relations]
      exact z
    next => simp

def uvLinear (I : Type) := linSpace (uVar I) (vVar I) (0 : Empty → UVPoly I)

omit [Fintype I] in
theorem map_uvLinear (f : UVPoly I →ₐ[ℂ] K) :
    (uvLinear I).map f.toLinearMap =
      linSpace (f ∘ uVar I) (f ∘ vVar I) (0 : Empty → K) := by
  unfold uvLinear linSpace
  rw [Submodule.map_span]
  congr 1
  ext z
  simp only [Set.mem_image,Set.mem_setOf_eq,Set.mem_range,Function.comp_apply,
    AlgHom.toLinearMap_apply,IsEmpty.exists_iff,or_false]
  constructor
  · rintro ⟨x,rfl|⟨i,rfl⟩|⟨i,rfl⟩,rfl⟩
    · exact Or.inl (map_one f)
    · exact Or.inr (Or.inl ⟨i,rfl⟩)
    · exact Or.inr (Or.inr ⟨i,rfl⟩)
  · rintro (rfl|⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨1,Or.inl rfl,map_one f⟩
    · exact ⟨_,Or.inr (Or.inl ⟨i,rfl⟩),rfl⟩
    · exact ⟨_,Or.inr (Or.inr ⟨i,rfl⟩),rfl⟩

omit [Fintype I] in
theorem uv_degree (I : Type) (n : ℕ) :
    uvLinear I ^ n ≤ restrictTotalDegree (I ⊕ I) ℂ n := by
  have one : uvLinear I ≤ restrictTotalDegree (I ⊕ I) ℂ 1 := by
    apply span_le.mpr
    rintro _ (rfl|⟨i,rfl⟩|⟨i,rfl⟩|⟨i,_⟩)
    · simp [mem_restrictTotalDegree]
    · simp [mem_restrictTotalDegree,uVar]
    · simp [mem_restrictTotalDegree,vVar]
    · exact i.elim
  induction n with
  | zero =>
    rw [pow_zero,Submodule.one_le,mem_restrictTotalDegree,totalDegree_one]
  | succ n ih =>
    rw [pow_succ]
    apply Submodule.mul_le.mpr
    intro p hp q hq
    rw [mem_restrictTotalDegree]
    exact (totalDegree_mul ..).trans (Nat.add_le_add
      ((mem_restrictTotalDegree _ _ _).mp (ih hp)) ((mem_restrictTotalDegree _ _ _).mp (one hq)))

theorem eval_out_kernel
    (eqn : ∀ i, equation T u v i ∈ relSpace r * linSpace u v r)
    {n : ℕ} {f : UVPoly I} (hf : f ∈ uvLinear I ^ n) (hz : outMap T f = 0) :
    substUV u v f ∈ relations (linSpace u v r) (relSpace r) n := by
  have dj := (mem_restrictTotalDegree _ _ _).mp (uv_degree I n hf)
  have mem : f ∈ outIdeal T := Ideal.Quotient.eq_zero_iff_mem.mp hz
  rw [← sum_homogeneousComponent f,map_sum]
  apply Submodule.sum_mem
  intro i hi
  have ineq : i ≤ n := (Nat.le_of_lt_succ (mem_range.mp hi)).trans dj
  have h := eval_component eqn mem i
  cases i with
  | zero =>
    rw [relations,Submodule.mem_bot] at h
    rw [h]; exact Submodule.zero_mem _
  | succ i =>
    cases n with
    | zero => omega
    | succ n =>
      rw [relations] at h ⊢
      exact (mul_le_mul_right (pow_le_pow_right₀ (one_le.mpr (lin_one u v r))
        (Nat.le_of_succ_le_succ ineq)) (relSpace r)) h
