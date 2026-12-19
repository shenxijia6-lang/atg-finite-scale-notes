import ATG.Contract
import ATG.Hilbert
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Coordinate ring on all u,v,X_i,Y_i with every entry of X_i Y_i set to zero. -/
namespace ATG
open Matrix MvPolynomial
noncomputable section

variable {D S K : Type} [CommRing K] [Algebra ℂ K]

def classVar (J : Ideal (MvPolynomial S ℂ)) : S → (MvPolynomial S ℂ ⧸ J) :=
  (Ideal.Quotient.mkₐ ℂ J) ∘ MvPolynomial.X

theorem free_in_quotient (J : Ideal (MvPolynomial S ℂ)) (v : S → K)
    (ev : ∀ p ∈ J, aeval v p = 0)
    {w : D → K} (ind : AlgebraicIndependent ℂ w) (free : ∀ i, w i ∈ Set.range v) :
    ∃ g : D → (MvPolynomial S ℂ ⧸ J), AlgebraicIndependent ℂ g ∧
      ∀ i, g i ∈ Set.range (classVar J) := by
  choose sel eq using free
  refine ⟨classVar J ∘ sel,?_,fun i => ⟨sel i,rfl⟩⟩
  let F := Ideal.Quotient.liftₐ J (aeval v) ev
  apply AlgebraicIndependent.of_comp F
  have h : F ∘ (classVar J ∘ sel) = w := by
    funext i
    change (F.comp (Ideal.Quotient.mkₐ ℂ J)) (X (sel i)) = _
    rw [show F.comp (Ideal.Quotient.mkₐ ℂ J) = aeval v from Ideal.Quotient.liftₐ_comp ..,
      aeval_X,eq]
  rw [h]
  exact ind

variable {I E : Type} {x y z : E → ℕ}
abbrev Variables (I : Type) (x y z : E → ℕ) := I ⊕ I ⊕ (Σ i, Slots (x i) (y i) (z i))

def matrixA {A : Type} (v : Variables I x y z → A) (i : E) :
    Matrix (Fin (x i)) (Fin (z i)) A :=
  Matrix.of fun a b => v (.inr (.inr ⟨i,.inl (a,b)⟩))

def matrixB {A : Type} (v : Variables I x y z → A) (i : E) :
    Matrix (Fin (z i)) (Fin (y i)) A :=
  Matrix.of fun a b => v (.inr (.inr ⟨i,.inr (a,b)⟩))

def zeroIdeal (I : Type) (x y z : E → ℕ) : Ideal (MvPolynomial (Variables I x y z) ℂ) :=
  let Xs : Variables I x y z → MvPolynomial (Variables I x y z) ℂ := X
  Ideal.span {p | ∃ (i : E) (a : Fin (x i)) (b : Fin (y i)), p = (matrixA Xs i * matrixB Xs i) a b}

theorem products_vanish (I : Type) (x y z : E → ℕ) (i : E) :
    matrixA (classVar (zeroIdeal I x y z)) i * matrixB (classVar (zeroIdeal I x y z)) i = 0 := by
  let J := zeroIdeal I x y z
  let F := Ideal.Quotient.mkₐ ℂ J
  let A := matrixA (X : Variables I x y z → MvPolynomial _ ℂ) i
  let B := matrixB (X : Variables I x y z → MvPolynomial _ ℂ) i
  change A.map F * B.map F = 0
  rw [← Matrix.map_mul]
  ext a b
  change Ideal.Quotient.mk J ((A * B) a b) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  unfold J zeroIdeal
  exact Ideal.subset_span ⟨i,a,b,rfl⟩

theorem zero_specialization (v : Variables I x y z → K) (h : ∀ i, matrixA v i * matrixB v i = 0) :
    ∀ p ∈ zeroIdeal I x y z, aeval v p = 0 := by
  change zeroIdeal I x y z ≤ RingHom.ker (aeval v)
  unfold zeroIdeal
  apply Ideal.span_le.mpr
  rintro p ⟨i,a,b,rfl⟩
  rw [SetLike.mem_coe,RingHom.mem_ker]
  simpa only [matrixA,matrixB,Matrix.mul_apply,of_apply,map_sum,map_mul,aeval_X,
    Matrix.zero_apply] using congrArg (fun M => M a b) (h i)

theorem quotient_budget [Fintype I] [DecidableEq I] [Fintype E] [Fintype D]
    (t : ∀ i, Tri I (x i) (y i) (z i))
    {T : I → I → I → ℤ} (ht : ModDiag T)
    (total : ∀ a b c, (T a b c : ℂ) = ∑ i, (t i).value a b c)
    (v : Variables I x y z → K) (h : ∀ i, matrixA v i * matrixB v i = 0)
    {w : D → K} (ind : AlgebraicIndependent ℂ w) (free : ∀ i, w i ∈ Set.range v)
    {cost : ℕ} (card : Fintype.card D + cost =
      Fintype.card (Σ i, Slots (x i) (y i) (z i)) + (Fintype.card I + Fintype.card I)) :
    Fintype.card I ≤ cost := by
  let J := zeroIdeal I x y z
  let c := classVar J
  let U := fun i : I => c (.inl i)
  let V := fun i : I => c (.inr (.inl i))
  let r := fun p : (Σ i, Slots (x i) (y i) (z i)) =>
    displacement (t p.1) U V (matrixA c p.1) (matrixB c p.1) p.2
  have hr (i : E) (p : Slots (x i) (y i) (z i)) :
      displacement (t i) U V (matrixA c i) (matrixB c i) p ∈ Set.range r := ⟨⟨i,p⟩,rfl⟩
  obtain ⟨g,hg,hg'⟩ := free_in_quotient J v (zero_specialization v h) ind free
  have lin : ∀ i, g i ∈ linSpace U V r := by
    intro i
    obtain ⟨a,ha⟩ := hg' i
    rw [← ha]
    rcases a with a|a|⟨j,⟨a,b⟩|⟨a,b⟩⟩
    · exact lin_u U V r a
    · exact lin_v U V r a
    · exact (chart_linear (hr j)).1 a b
    · exact (chart_linear (hr j)).2 a b
  have eqn : ∀ k, equation T U V k ∈ relSpace r * linSpace U V r := by
    intro k
    change bil U V (fun a b => (T a b k : ℂ)) ∈ _
    simp only [total,bil_sum]
    exact Submodule.sum_mem _ fun i _ => chart_relation (hr i) (products_vanish I x y z i) k
  exact hilbert_capacity ht eqn hg lin card
