import ATG.FiniteSites

/-! Based definitions for the external plane hypotheses. All dimensions
and maps vary. A restriction is given by a matrix at each site, with no
positivity or integrality requirement on its entries. -/
namespace ATG
open Finset
open scoped Classical
noncomputable section

variable {S K : Type} [Fintype S] [Field K] {I J : S → Type}

def arrayAct [∀ s, Fintype (I s)] (A : ∀ s, I s → J s → K) (X : Cells I → K) :
    Cells J → K :=
  fun w => ∑ v : Cells I, X v * ∏ s, A s (v s) (w s)

def copyMatrix (f : ∀ s, I s → J s) (s : S) (i : I s) (j : J s) : K :=
  if j = f s i then 1 else 0

def arraySum [∀ s, Fintype (I s)] [∀ s, Fintype (J s)] (X : Cells I → K) (Y : Cells J → K) :
    Cells (fun s => I s ⊕ J s) → K :=
  arrayAct (copyMatrix (J := fun s => I s ⊕ J s) (fun _ => Sum.inl)) X +
  arrayAct (copyMatrix (J := fun s => I s ⊕ J s) (fun _ => Sum.inr)) Y

def arrayProduct (X : Cells I → K) (Y : Cells J → K) :
    Cells (fun s => I s × J s) → K :=
  fun w => X (fun s => (w s).1) * Y (fun s => (w s).2)

def arrayPower (X : Cells I → K) (n : ℕ) : Cells (fun s => Fin n → I s) → K :=
  fun w => ∏ i, X (fun s => w s i)

def arrayCell (w : Cells I) (c : K) : Cells I → K := fun v => if v = w then c else 0

/-- A §3, restriction-monotone unital semiring homomorphism.
All sets under consideration have positive diameter. -/
structure ArrayPoint (K S : Type) [Field K] [Fintype S] where
  value : ∀ {I : S → Type} [∀ s, Fintype (I s)], (Cells I → K) → ℝ
  nn : ∀ {I : S → Type} [∀ s, Fintype (I s)] (X : Cells I → K), 0 ≤ value X
  zero : ∀ {I : S → Type} [∀ s, Fintype (I s)], value (0 : Cells I → K) = 0
  unit : value (fun _ : Cells (fun _ => Unit) => (1 : K)) = 1
  mono : ∀ {I J : S → Type} [∀ s, Fintype (I s)] [∀ s, Fintype (J s)]
    (A : ∀ s, I s → J s → K) (X : Cells I → K), value (arrayAct A X) ≤ value X
  add : ∀ {I J : S → Type} [∀ s, Fintype (I s)] [∀ s, Fintype (J s)]
    (X : Cells I → K) (Y : Cells J → K), value (arraySum X Y) = value X + value Y
  mul : ∀ {I J : S → Type} [∀ s, Fintype (I s)] [∀ s, Fintype (J s)]
    (X : Cells I → K) (Y : Cells J → K), value (arrayProduct X Y) = value X * value Y

variable [∀ s, Fintype (I s)] [∀ s, Fintype (J s)] (φ : ArrayPoint K S)

omit [∀ s, Fintype (J s)] in
theorem array_relabel (e : ∀ s, I s ≃ J s) (X : Cells I → K) :
    arrayAct (copyMatrix (fun s => e s)) X = fun w => X (fun s => (e s).symm (w s)) := by
  funext w
  let v : Cells I := fun s => (e s).symm (w s)
  rw [arrayAct,sum_eq_single v]
  · simp [v,copyMatrix]
  · intro u _ hu
    obtain ⟨s,hs⟩ := Function.ne_iff.mp hu
    have h : w s ≠ e s (u s) := fun eq => hs (by simp [v,eq])
    rw [prod_eq_zero (mem_univ s) (by simp [copyMatrix,h]),mul_zero]
  · simp

theorem ArrayPoint.relabel (e : ∀ s, I s ≃ J s) (X : Cells I → K) (Y : Cells J → K)
    (h : ∀ w, X w = Y (fun s => e s (w s))) :
    φ.value X = φ.value Y := by
  have left := φ.mono (copyMatrix (fun s => (e s).symm)) Y
  have right := φ.mono (copyMatrix (fun s => e s)) X
  rw [array_relabel, show (fun w : Cells I => Y (fun s => (e s).symm.symm (w s))) = X from
    (funext h).symm] at left
  rw [array_relabel,show (fun w : Cells J => X (fun s => (e s).symm (w s))) = Y by
    funext w; rw [h]; simp] at right
  exact le_antisymm left right

omit [∀ s, Fintype (I s)] in
theorem array_from_scalar (w : Cells I) (c : S → K) :
    arrayAct (I := fun _ => Unit) (J := I)
      (fun s _ j => if j = w s then c s else 0) (fun _ => 1) = arrayCell w (∏ s, c s) := by
  funext v
  simp only [arrayAct,Fintype.sum_unique,one_mul,arrayCell]
  split
  next eq => simp [eq]
  next ne =>
    obtain ⟨s,hs⟩ := Function.ne_iff.mp ne
    exact prod_eq_zero (mem_univ s) (if_neg hs)

theorem array_to_scalar (w : Cells I) (c : S → K) (X : Cells I → K) :
    arrayAct (J := fun _ => Unit) (fun s i _ => if i = w s then c s else 0) X =
      fun _ => X w * ∏ s, c s := by
  funext v
  rw [arrayAct,sum_eq_single w]
  · simp
  · intro u _ h
    obtain ⟨s,hs⟩ := Function.ne_iff.mp h
    rw [prod_eq_zero (mem_univ s) (if_neg hs),mul_zero]
  · simp

theorem ArrayPoint.cell [Nonempty S] (w : Cells I) {c : K} (hc : c ≠ 0) :
    φ.value (arrayCell w c) = 1 := by
  obtain ⟨s⟩ := ‹Nonempty S›
  let f := fun a : K => fun t : S => if t = s then a else 1
  have product (a : K) : ∏ t, f a t = a := by simp [f]
  apply le_antisymm
  · have h := φ.mono (I := fun _ => Unit) (J := I)
      (fun t _ j => if j = w t then f c t else 0) (fun _ => 1)
    rwa [array_from_scalar,product,φ.unit] at h
  · have h := φ.mono (J := fun _ => Unit)
      (fun t i _ => if i = w t then f c⁻¹ t else 0) (arrayCell w c)
    rw [array_to_scalar,product,show arrayCell w c w = c by simp [arrayCell],
      mul_inv_cancel₀ hc,φ.unit] at h
    exact h

