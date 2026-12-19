import ATG.Quotient
import ATG.ExtensionVars
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Topology.Algebra.MvPolynomial

/-! Complex points of the block chart. Every free coordinate has
a fixed slot before the values of the variables are chosen. -/
namespace ATG
open Matrix MvPolynomial Finset
noncomputable section

variable {x y z j : ℕ}

def splitBlock {n j : ℕ} (h : j ≤ n) : Fin n ≃ Fin j ⊕ Fin (n-j) :=
  (finCongr (Nat.add_sub_of_le h).symm).trans finSumFinEquiv.symm

def chartSlot (hx : j ≤ x) (hz : j ≤ z) : Free x y z j → Slots x y z
  | .inl (a,b) => .inl ((splitBlock hx).symm (.inl a),(splitBlock hz).symm (.inl b))
  | .inr (.inl (a,b)) => .inl ((splitBlock hx).symm (.inl a),(splitBlock hz).symm (.inr b))
  | .inr (.inr (.inl (a,b))) => .inl ((splitBlock hx).symm (.inr a),(splitBlock hz).symm (.inl b))
  | .inr (.inr (.inr (a,b))) => .inr ((splitBlock hz).symm (.inr a),b)

def pivot (t : Free x y z j → ℂ) : Matrix (Fin j) (Fin j) ℂ :=
  Matrix.of (fun a b => t (.inl (a,b)))

theorem chart_at (hx : j ≤ x) (hz : j ≤ z) {t : Free x y z j → ℂ}
    (unit : (pivot t).det ≠ 0) :
    ∃ w : Slots x y z → ℂ, (∀ d, w (chartSlot hx hz d) = t d) ∧
      ∀ (a : Fin x) (b : Fin y), ∑ k : Fin z, w (.inl (a,k)) * w (.inr (k,b)) = 0 := by
  let U := pivot t
  let V : Matrix (Fin j) (Fin (z-j)) ℂ := Matrix.of fun a b => t (.inr (.inl (a,b)))
  let W : Matrix (Fin (x-j)) (Fin j) ℂ := Matrix.of fun a b => t (.inr (.inr (.inl (a,b))))
  let H : Matrix (Fin (z-j)) (Fin y) ℂ := Matrix.of fun a b => t (.inr (.inr (.inr (a,b))))
  let A := fromBlocks U V W (W * (U⁻¹ * V))
  let B := fromRows (-(U⁻¹ * V * H)) H
  have eq : A * B = 0 := by
    unfold A B
    rw [fromBlocks_mul_fromRows,Matrix.mul_neg,Matrix.mul_neg,← Matrix.mul_assoc,
      mul_nonsing_inv_cancel_left U V (isUnit_iff_ne_zero.mpr unit),
      ← Matrix.mul_assoc W,neg_add_cancel,neg_add_cancel,fromRows_zero]
  let f := splitBlock hx
  let g := splitBlock hz
  let w : Slots x y z → ℂ := Sum.elim (fun p => A (f p.1) (g p.2)) (fun p => B (g p.1) p.2)
  refine ⟨w,?_,?_⟩
  · rintro (⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩) <;> simp [chartSlot,w,A,U,pivot,B,V,W,H,f,g]
  · intro a b
    change (A.submatrix f g * B.submatrix g id) a b = 0
    rw [submatrix_mul_equiv,eq]; rfl

theorem chart_zero (x y z : ℕ) (Y : Matrix (Fin z) (Fin y) ℂ) :
    (0 : Matrix (Fin x) (Fin z) ℂ) * Y = 0 ∧
    Fintype.card (Free x y z 0) = z*y ∧
    ∀ t : Free x y z 0 → ℂ, (pivot t).det = 1 := by
  simp [Free,pivot]

theorem chart_count (hx : j ≤ x) (hz : j ≤ z) (y : ℕ) :
    Fintype.card (Slots x y z) = z*(x+y) ∧
    Fintype.card (Free x y z j) = j*(x+z-j)+(z-j)*y ∧
    Fintype.card (Free x y z j) = z*(x+y)-((x-j)*(z-j)+j*y) := by
  have c : Fintype.card (Slots x y z) = z*(x+y) := by simp [Slots]; ring
  refine ⟨c,?_,?_⟩
  · simp only [Free,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    rw [show x+z-j = j+(z-j)+(x-j) by omega]
    ring
  · have t := free_count hx hz y
    omega

theorem open_identity {D : Type} (f p : MvPolynomial D ℂ) (nf : f ≠ 0)
    (vanish : ∀ t : D → ℂ, eval t f ≠ 0 → eval t p = 0) : p = 0 := by
  have h : p*f = 0 := by
    apply MvPolynomial.funext
    intro t
    rw [map_mul,map_zero]
    by_cases h : eval t f = 0
    · rw [h,mul_zero]
    · rw [vanish t h,zero_mul]
  exact (mul_eq_zero.mp h).resolve_right nf

variable {E : Type} {X Y Z J : E → ℕ}

abbrev AllSlots (X Y Z : E → ℕ) := Σ i, Slots (X i) (Y i) (Z i)
abbrev AllFree (X Y Z J : E → ℕ) := Σ i, Free (X i) (Y i) (Z i) (J i)
abbrev Entries (X Y : E → ℕ) := Σ i, Fin (X i) × Fin (Y i)

def productEntry (X Y Z : E → ℕ) (u : Entries X Y) : MvPolynomial (AllSlots X Y Z) ℂ :=
  ∑ k : Fin (Z u.1), MvPolynomial.X ⟨u.1,.inl (u.2.1,k)⟩ *
    MvPolynomial.X ⟨u.1,.inr (k,u.2.2)⟩

def baseIdeal (X Y Z : E → ℕ) : PolyIdeal (AllSlots X Y Z) ℂ :=
  Ideal.span (Set.range (productEntry X Y Z))

theorem product_quadratic (X Y Z : E → ℕ) (u : Entries X Y) :
    (productEntry X Y Z u).IsHomogeneous 2 := by
  change _ ∈ homogeneousSubmodule (AllSlots X Y Z) ℂ 2
  apply Submodule.sum_mem; intro k _
  exact (isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _)

def slotChoice (Y : E → ℕ) (hx : ∀ i, J i ≤ X i) (hz : ∀ i, J i ≤ Z i) :
    AllFree X Y Z J → AllSlots X Y Z := fun d => ⟨d.1,chartSlot (hx d.1) (hz d.1) d.2⟩

variable [Fintype E]

def pivotProduct (X Y Z J : E → ℕ) : MvPolynomial (AllFree X Y Z J) ℂ :=
  ∏ i, (Matrix.of fun a b : Fin (J i) => MvPolynomial.X
    (⟨i,.inl (a,b)⟩ : AllFree X Y Z J) : Matrix _ _ (MvPolynomial _ ℂ)).det

theorem pivot_eval (t : AllFree X Y Z J → ℂ) :
    eval t (pivotProduct X Y Z J) =
    ∏ i, (pivot (x := X i) (y := Y i) (z := Z i) (j := J i) (fun d => t ⟨i,d⟩)).det := by
  rw [pivotProduct,map_prod]
  apply prod_congr rfl; intro i _
  rw [RingHom.map_det]
  congr 1; ext a b
  simp [pivot,RingHom.mapMatrix_apply]

theorem domain_open (X Y Z J : E → ℕ) :
    let S := {t | eval t (pivotProduct X Y Z J) ≠ 0}
    IsOpen S ∧ S.Nonempty := by
  intro S
  refine ⟨isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const,?_⟩
  let t : AllFree X Y Z J → ℂ := fun d => Sum.elim
    (fun p => if p.1 = p.2 then 1 else 0) (fun _ => 0) d.2
  have e (i : E) : pivot (x := X i) (y := Y i) (z := Z i) (j := J i)
      (fun d => t ⟨i,d⟩) = 1 := by
    ext; simp [t,pivot,Matrix.one_apply]
  refine ⟨t,?_⟩
  change eval t (pivotProduct X Y Z J) ≠ 0
  simp [pivot_eval,e]

theorem chart_solutions (hx : ∀ i, J i ≤ X i) (hz : ∀ i, J i ≤ Z i)
    {t : AllFree X Y Z J → ℂ} (ht : eval t (pivotProduct X Y Z J) ≠ 0) :
    ∃ w : AllSlots X Y Z → ℂ, w ∘ slotChoice Y hx hz = t ∧
      ∀ p ∈ baseIdeal X Y Z, eval w p = 0 := by
  rw [pivot_eval,prod_ne_zero_iff] at ht
  choose a ha hprod using fun i => chart_at (hx i) (hz i) (ht i (mem_univ i))
  let w : AllSlots X Y Z → ℂ := fun d => a d.1 d.2
  refine ⟨w,?_,?_⟩
  · funext d
    exact ha _ _
  · change baseIdeal X Y Z ≤ RingHom.ker (eval w)
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨i,r,s⟩,rfl⟩
    rw [SetLike.mem_coe,RingHom.mem_ker]
    simp only [productEntry,map_sum,map_mul,eval_X]
    exact hprod i r s

theorem chart_polynomial (hx : ∀ i, J i ≤ X i) (hz : ∀ i, J i ≤ Z i)
    (p : MvPolynomial (AllFree X Y Z J) ℂ)
    (h : ∀ w : AllSlots X Y Z → ℂ, (∀ f ∈ baseIdeal X Y Z, eval w f = 0) →
      eval (w ∘ slotChoice Y hx hz) p = 0) : p = 0 := by
  obtain ⟨t,ht⟩ := (domain_open X Y Z J).2
  have ne : pivotProduct X Y Z J ≠ 0 := by
    intro e
    exact ht (by rw [e,map_zero])
  apply open_identity _ p ne
  intro s hs
  obtain ⟨w,e,hw⟩ := chart_solutions hx hz hs
  rw [← e]; exact h w hw

theorem chart_independent (Y : E → ℕ) (hx : ∀ i, J i ≤ X i) (hz : ∀ i, J i ≤ Z i) :
    AlgebraicIndependent ℂ (classVar (baseIdeal X Y Z) ∘ slotChoice Y hx hz) := by
  let f := slotChoice Y hx hz
  let q := Ideal.Quotient.mkₐ ℂ (baseIdeal X Y Z)
  have e : aeval (classVar (baseIdeal X Y Z) ∘ f) = q.comp (rename f) := by
    ext d; simp [classVar,q]
  rw [algebraicIndependent_iff_injective_aeval,e]
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  have mem : rename f p ∈ baseIdeal X Y Z := Ideal.Quotient.eq_zero_iff_mem.mp hp
  apply chart_polynomial hx hz p
  intro w hw
  rw [← eval_rename]; exact hw _ mem
