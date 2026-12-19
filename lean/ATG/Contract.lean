import ATG.Chart

/-!
Three local complex matrices in the bases of the incident lines.
The row at each output label is completely arbitrary. There is no
integrality constraint on any factor or summand.
-/
namespace ATG
open Matrix Finset Submodule
noncomputable section

structure Tri (I : Type) (x y z : ℕ) where
  left : I → Fin x → Fin z → ℂ
  right : I → Fin z → Fin y → ℂ
  out : I → Fin x → Fin y → ℂ

variable {I P K : Type} {x y z : ℕ}

def Tri.value (t : Tri I x y z) (a b c : I) :=
  ∑ i, ∑ j, ∑ k, (t.left a i k * t.right b k j) * t.out c i j

def Tri.restrict {J : Type} (t : Tri I x y z) (f : J → I) : Tri J x y z :=
  ⟨t.left ∘ f,t.right ∘ f,t.out ∘ f⟩

variable [Fintype I] [CommRing K] [Algebra ℂ K]

def form (u : I → K) (a : I → ℂ) := ∑ i, a i • u i
def bil (u v : I → K) (a : I → I → ℂ) := ∑ i, ∑ j, a i j • (u i * v j)

theorem bil_sum {E : Type} [Fintype E] (u v : I → K) (a : E → I → I → ℂ) :
    bil u v (fun i j => ∑ k, a k i j) = ∑ k, bil u v (a k) := by
  simp only [bil, sum_smul]
  rw [sum_comm (f := fun k i => ∑ j, a k i j • (u i * v j))]
  exact sum_congr rfl fun i _ => sum_comm

theorem bil_product (u v : I → K) (a b : I → ℂ) (c : ℂ) :
    bil u v (fun i j => a i * b j * c) = c • (form u a * form v b) := by
  simp only [bil, form, sum_mul, mul_sum, smul_sum, smul_mul_assoc, mul_smul_comm,
    smul_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  congr 1
  ring

def Tri.L (t : Tri I x y z) (u : I → K) (i : Fin x) (k : Fin z) :=
  form u (fun a => t.left a i k)

def Tri.R (t : Tri I x y z) (v : I → K) (k : Fin z) (j : Fin y) :=
  form v (fun b => t.right b k j)

theorem Tri.contract (t : Tri I x y z) (u v : I → K) (c : I) :
    bil u v (fun a b => t.value a b c) =
      ∑ i, ∑ j, t.out c i j • ∑ k, t.L u i k * t.R v k j := by
  unfold Tri.value Tri.L Tri.R
  simp only [bil_sum, bil_product, smul_sum]

def displacement (t : Tri I x y z) (u v : I → K)
    (A : Matrix (Fin x) (Fin z) K) (B : Matrix (Fin z) (Fin y) K) : Slots x y z → K
  | .inl (i,k) => t.L u i k - A i k
  | .inr (k,j) => t.R v k j - B k j

theorem form_mem {S : Submodule ℂ K} {u : I → K}
    (h : ∀ i, u i ∈ S) (a : I → ℂ) : form u a ∈ S :=
  S.sum_mem fun i _ => S.smul_mem _ (h i)

theorem chart_linear {t : Tri I x y z} {u v : I → K}
    {A : Matrix (Fin x) (Fin z) K} {B : Matrix (Fin z) (Fin y) K}
    {r : P → K} (hr : ∀ p, displacement t u v A B p ∈ Set.range r) :
    (∀ i k, A i k ∈ linSpace u v r) ∧ (∀ k j, B k j ∈ linSpace u v r) := by
  constructor
  · intro i k
    obtain ⟨p,h⟩ := hr (.inl (i,k))
    have g := lin_r u v r p
    rw [h, displacement] at g
    simpa using (linSpace u v r).sub_mem (show t.L u i k ∈ linSpace u v r from
      form_mem (lin_u u v r) _) g
  · intro k j
    obtain ⟨p,h⟩ := hr (.inr (k,j))
    have g := lin_r u v r p
    rw [h, displacement] at g
    simpa using (linSpace u v r).sub_mem (show t.R v k j ∈ linSpace u v r from
      form_mem (lin_v u v r) _) g

theorem chart_relation {t : Tri I x y z} {u v : I → K}
    {A : Matrix (Fin x) (Fin z) K} {B : Matrix (Fin z) (Fin y) K}
    {r : P → K} (hr : ∀ p, displacement t u v A B p ∈ Set.range r) (hz : A*B = 0) (c : I) :
    bil u v (fun a b => t.value a b c) ∈ relSpace r * linSpace u v r := by
  rw [Tri.contract]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  have zero : ∑ k, A i k * B k j = 0 := congrArg (fun M => M i j) hz
  rw [← sub_zero (∑ k, t.L u i k * t.R v k j), ← zero, ← sum_sub_distrib]
  apply Submodule.sum_mem
  intro k _
  have e : t.L u i k * t.R v k j - A i k * B k j =
      displacement t u v A B (.inl (i,k)) * t.R v k j +
      displacement t u v A B (.inr (k,j)) * A i k := by
    simp only [displacement]
    ring
  rw [e]
  exact Submodule.add_mem _ (mul_mem_mul (subset_span (hr _)) (form_mem (lin_v u v r) _))
    (mul_mem_mul (subset_span (hr _)) ((chart_linear hr).1 i k))
