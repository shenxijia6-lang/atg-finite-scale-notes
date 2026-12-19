import ATG.FiniteSites
import ATG.FiniteGeometry
import ATG.Labels

/-! Each index is read by a nonempty subset. Different indices may
have the same readers. A label of size one is permitted. -/
namespace ATG
open Real Finset
open scoped Classical
noncomputable section

structure LabelFamily (S : Type) where
  count : ℕ
  d : Fin count → ℕ
  pos : ∀ i, 0 < d i
  readers : Fin count → Finset S
  used : ∀ i, (readers i).Nonempty

variable {S : Type} (Y : LabelFamily S)

abbrev LabelFamily.Choices := (i : Fin Y.count) → Fin (Y.d i)
abbrev LabelFamily.localAt (s : S) :=
  (i : {i // s ∈ Y.readers i}) → Fin (Y.d i)
abbrev LabelFamily.localPower (n : ℕ) := fun s => Fin n → Y.localAt s

def LabelFamily.entries : Y.Choices ↪ Cells Y.localAt where
  toFun u _ i := u i
  inj' := by
    intro u v eq
    funext i
    obtain ⟨s,hs⟩ := Y.used i
    exact congrFun (congrFun eq s) ⟨i,hs⟩

def LabelFamily.powerEntries (n : ℕ) : (Fin n → Y.Choices) ↪ Cells (Y.localPower n) where
  toFun u s k := Y.entries (u k) s
  inj' := by
    intro u v eq
    funext k
    apply Y.entries.injective
    exact funext (fun s => congrFun (congrFun eq s) k)

theorem LabelFamily.choice_pos : 0 < Fintype.card Y.Choices :=
  Fintype.card_pos_iff.mpr ⟨fun i => ⟨0,Y.pos i⟩⟩

def LabelFamily.weights (P : S ↪ Plane) (i : Fin Y.count) :=
  semi (convexHull ℝ (P '' (Y.readers i : Set S))) * B (Y.d i)

def LabelFamily.weight (P : S ↪ Plane) : ℝ := ∑ i, Y.weights P i

def LabelFamily.wires := ∀ i, (Y.readers i).card = 2

theorem LabelFamily.weight_nonneg (P : S ↪ Plane) : 0 ≤ Y.weight P := by
  apply sum_nonneg
  intro i _
  have h := (Y.readers i).finite_toSet.image P
  have n := ((Y.readers i).coe_nonempty.mpr (Y.used i)).image P
  rw [LabelFamily.weights,finite_semi h n]
  exact mul_nonneg (semi_nonneg h n) (B_nn (Y.pos i))

theorem LabelFamily.wire_price (P : S ↪ Plane) (i : Fin Y.count) {s t : S}
    (h : (Y.readers i : Set S) = {s,t}) :
    Y.weights P i = length (P s) (P t) * B (Y.d i) := by
  rw [LabelFamily.weights,h,Set.image_pair,semi_wire]

theorem LabelFamily.singleton_price (P : S ↪ Plane) (i : Fin Y.count) {s : S}
    (h : (Y.readers i : Set S) = {s}) : Y.weights P i = 0 := by
  rw [LabelFamily.weights,h,Set.image_singleton,finite_semi (by simp) (by simp),
    semi_singleton,zero_mul]

variable [Fintype S]

def LabelFamily.tensor : SiteTensor Y.localAt := supportedTensor Y.entries
def LabelFamily.power (n : ℕ) : SiteTensor (Y.localPower n) := supportedTensor (Y.powerEntries n)

theorem LabelFamily.expand :
    Y.tensor = ∑ u : Y.Choices, PiTensorProduct.tprod ℂ
      (fun s => basisVec (Y.entries u s)) := by
  simp only [tensor,supportedTensor,siteBasis_pure]

theorem LabelFamily.power_coeff (n : ℕ) (w : Cells (Y.localPower n)) :
    siteCoeff _ (Y.power n) w =
      ∏ k, siteCoeff _ Y.tensor (fun s => w s k) := by
  simp only [power,tensor,supported_coeff]
  have e : w ∈ Set.range (Y.powerEntries n) ↔
      ∀ k, (fun s => w s k) ∈ Set.range Y.entries := by
    constructor
    · rintro ⟨u,rfl⟩ k
      exact ⟨u k,rfl⟩
    · intro h
      choose u hu using h
      exact ⟨u,funext (fun s => funext (fun k => congrFun (hu k) s))⟩
  by_cases h : ∀ k, (fun s => w s k) ∈ Set.range Y.entries
  · rw [if_pos (e.mpr h)]
    symm
    apply prod_eq_one
    intro k _
    exact if_pos (h k)
  · rw [if_neg (mt e.mp h)]
    obtain ⟨k,hk⟩ := not_forall.mp h
    symm
    apply prod_eq_zero (mem_univ k)
    exact if_neg hk

theorem LabelFamily.power_norm (n : ℕ) :
    siteNorm (Y.power n) = (siteNorm Y.tensor)^n := by
  simp only [power,tensor,supported_norm,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  exact (Real.sqrt_eq_rpow _).trans (by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast_mul (by positivity),
      ← Real.rpow_mul_natCast (by positivity),mul_comm])

theorem LabelFamily.power_norm_pos (n : ℕ) : 0 < siteNorm (Y.power n) := by
  rw [power_norm,tensor,supported_norm]
  have := Y.choice_pos
  positivity

def LabelFamily.allCount := Fintype.card (Cells Y.localAt)

theorem LabelFamily.power_count (n : ℕ) :
    Fintype.card (Cells (Y.localPower n)) = Y.allCount^n := by
  simp [allCount,Cells,localPower,Fintype.card_pi,prod_pow]

omit [Fintype S] in
theorem LabelFamily.local_bits (s : S) :
    B (Fintype.card (Y.localAt s)) = ∑ i, if s ∈ Y.readers i then B (Y.d i) else 0 := by
  have h := parallel_cost (fun i : {i // s ∈ Y.readers i} => Y.d i) (fun i => Y.pos _) 1
  simp only [one_mul] at h
  rw [← sum_filter,sum_subtype _ (p := fun i => s ∈ Y.readers i) (by simp)]
  simp only [localAt,Fintype.card_pi,Fintype.card_fin]
  exact h.symm

theorem LabelFamily.all_bits :
    B Y.allCount = ∑ i, (Y.readers i).card * B (Y.d i) := by
  have pos (s : S) : 0 < Fintype.card (Y.localAt s) :=
    Fintype.card_pos_iff.mpr ⟨fun i => ⟨0,Y.pos i⟩⟩
  have e := parallel_cost (fun s => Fintype.card (Y.localAt s)) pos 1
  simp only [one_mul] at e
  unfold allCount Cells
  rw [Fintype.card_pi,← e]
  simp_rw [Y.local_bits]
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => ?_)
  rw [← sum_filter,show (univ.filter fun s => s ∈ Y.readers i) = Y.readers i by ext; simp]
  simp
