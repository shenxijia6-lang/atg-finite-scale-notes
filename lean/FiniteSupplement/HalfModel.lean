import FiniteSupplement.Slices
import HalfError

/-! Supplement, lines 115–133. The integer arrays g and l encode the actual
errors G=2g and L=l/2 in ONE fixed three-site output. -/
namespace ATG.FiniteSupplement
open Finset Matrix Real
open scoped Kronecker
noncomputable section
variable {x y z : ℕ}

def HalfData (Z G L : Out3 3) : Prop :=
  shared3 3 = Z + G + L ∧
  (∀ i, ∃ u : ℤ, coeff3 3 Z i = (u:ℂ)/2) ∧
  (∀ i, ∃ g : ℤ, coeff3 3 G i = (2:ℂ)*g) ∧
  frob (coeff3 3) L ≤ 1/2

def HalfEntries (Z : Out3 3) (g l : Cube 3 → ℤ) : Prop :=
  (∑ p, (l p)^2) ≤ 1 ∧ ∀ p,
    coeff3 3 Z p = (diagonal3 3 p:ℂ) - 2*(g p:ℂ) - (l p:ℂ)/2

theorem actual_half (Z : Out3 3) :
    Admissible (coeff3 3) (shared3 3) Z 1 1 (halfBudget 3) false ↔
      ∃ G L, HalfData Z G L := by
  have h := (half_budget (show 1 ≤ 3 by decide)).2.2.1
  simp only [Admissible,HalfData,pow_one,Bool.false_eq_true,false_implies,true_and,
    (show frob (coeff3 3) (shared3 3) = √(↑(3:ℕ)) from tensor_norm3 3),h]

theorem half_norm (L : Out3 3) (l : Cube 3 → ℤ)
    (c : ∀ p, coeff3 3 L p = (l p:ℂ)/2) :
    frob (coeff3 3) L ≤ 1/2 ↔ (∑ p, (l p)^2) ≤ 1 := by
  have e : (∑ p, ‖coeff3 3 L p‖^2) = (↑(∑ p, (l p)^2 : ℤ) : ℝ)/4 := by
    rw [Int.cast_sum,Finset.sum_div]
    apply sum_congr rfl
    intro p _
    rw [c,norm_div,Complex.norm_intCast,div_pow,sq_abs,Int.cast_pow]
    norm_num
  rw [frob,e,sqrt_le_iff,and_iff_right (by norm_num : (0:ℝ) ≤ 1/2)]
  have t : ∀ a : ℝ, a/4 ≤ (1/2:ℝ)^2 ↔ a ≤ 1 := by
    intro a
    constructor <;> intro h <;> linarith
  rw [t]
  norm_cast

theorem half_fixed (Z G L : Out3 3) :
    HalfData Z G L ↔ ∃ g l : Cube 3 → ℤ,
      (∀ p, coeff3 3 G p = (2:ℂ)*g p) ∧ (∀ p, coeff3 3 L p = (l p:ℂ)/2) ∧
      HalfEntries Z g l := by
  constructor
  · rintro ⟨sum,grid,mult,small⟩
    choose u hu using grid
    choose g hg using mult
    let l : Cube 3 → ℤ := fun p => 2*diagonal3 3 p - u p - 4*g p
    have entry (p : Cube 3) :
        (diagonal3 3 p:ℂ) = coeff3 3 Z p + 2*(g p:ℂ) + coeff3 3 L p := by
      rw [← shared3_coeff, sum, map_add, map_add, Pi.add_apply, Pi.add_apply, hg]
    have hl (p) : coeff3 3 L p = (l p:ℂ)/2 := by
      unfold l
      push_cast
      rw [entry,hu]
      ring
    refine ⟨g,l,hg,hl,(half_norm L l hl).mp small,?_⟩
    intro p
    rw [entry,hl]
    ring
  · rintro ⟨g,l,hg,hl,small,c⟩
    refine ⟨coeff3_inj 3 ?_,?_,fun p => ⟨_,hg p⟩,(half_norm L l hl).mpr small⟩
    · funext p
      rw [shared3_coeff,map_add,map_add,Pi.add_apply,Pi.add_apply,c,hg,hl]
      ring
    · intro p
      refine ⟨2*diagonal3 3 p - 4*g p - l p,?_⟩
      rw [c]
      push_cast
      ring

theorem half_entries_iff (Z : Out3 3) :
    Admissible (coeff3 3) (shared3 3) Z 1 1 (halfBudget 3) false ↔
      ∃ g l, HalfEntries Z g l := by
  rw [actual_half]
  constructor
  · rintro ⟨G,L,data⟩
    obtain ⟨g,l,_,_,w⟩ := (half_fixed Z G L).mp data
    exact ⟨g,l,w⟩
  · rintro ⟨g,l,w⟩
    refine ⟨realize (fun p => (2:ℂ)*g p), realize (fun p => (l p:ℂ)/2),
      (half_fixed _ _ _).mpr ⟨g,l,?_,?_,w⟩⟩ <;> intro p <;> rw [realize_coeff]

theorem target_entry (i j k : Fin 3) :
    (diagonal3 3 (i,j,k):ℂ) = if i=j ∧ j=k then 1 else 0 := by
  simp only [diagonal3,diag3]
  split_ifs <;> simp_all

/-- This is equality of the feasible width sets, with the same three maps
for all coordinates and the same pair of errors for both cuts. -/
theorem half_iff :
    ATGSupplement.HalfOK x y z ↔
      ∃ T : Maps3 3 x y z, Admissible (coeff3 3) (shared3 3) T.output 1 1 (halfBudget 3) false := by
  constructor
  · rintro ⟨A,D,M,g,l,sq,eq⟩
    refine ⟨fromFaces A D M,(half_entries_iff _).mpr ⟨g,l,sq,?_⟩⟩
    rintro ⟨i,j,k⟩
    rw [fromFaces_coeff,eq,target_entry]
  · rintro ⟨T,a⟩
    obtain ⟨g,l,sq,eq⟩ := (half_entries_iff _).mp a
    refine ⟨leftMatrix T,rightMatrix T,middleFace T,g,l,sq,?_⟩
    intro i j k
    rw [face_product,face,Matrix.of_apply,eq,target_entry]

end
end ATG.FiniteSupplement
