import ATG.ProductGeometry
import ATG.FixedPoint

/-! Laws from A, Theorem 1.1, specialized to the formats actually used.
The family comes from the whole plane externally. A set of restrictions
at a single placement does not assert plane compatibility. -/
namespace ATG
open Real Finset
open scoped Classical
noncomputable section

variable {S : Type}

def LabelFamily.single (Y : LabelFamily S) (i : Fin Y.count) : LabelFamily S where
  count := 1
  d _ := Y.d i
  pos _ := Y.pos i
  readers _ := Y.readers i
  used _ := Y.used i

variable [Fintype S]

structure SitePoint (P : S ↪ Plane) where
  value : ∀ {I : S → Type} [∀ s, Fintype (I s)], SiteTensor I → ℝ
  zero : ∀ {I : S → Type} [∀ s, Fintype (I s)], value (0 : SiteTensor I) = 0
  pos : ∀ {I : S → Type} [∀ s, Fintype (I s)] (X : SiteTensor I), X ≠ 0 → 0 < value X
  simple : ∀ {I : S → Type} [∀ s, Fintype (I s)] (w : Cells I) (c : ℂ),
    c ≠ 0 → value (c • siteBasis I w) = 1
  mono : ∀ {I J : S → Type} [∀ s, Fintype (I s)] [∀ s, Fintype (J s)]
    (A : ∀ s, Vec (I s) →ₗ[ℂ] Vec (J s)) (X : SiteTensor I), value (atSites A X) ≤ value X
  direct : ∀ {I : S → Type} [∀ s, Fintype (I s)] (X Y : SiteTensor I),
    value (tagSum X Y) = value X + value Y
  label : ∀ (Y : LabelFamily S) (i : Fin Y.count),
    value (Y.single i).tensor = (2:ℝ)^(Y.weights P i / placedSemi P)
  multiply : ∀ Y : LabelFamily S, value Y.tensor = ∏ i, value (Y.single i).tensor
  repeatLabel : ∀ (Y : LabelFamily S) (n : ℕ), value (Y.power n) = (value Y.tensor)^n

structure SiteSpectrum (P : S ↪ Plane) where
  points : Set (SitePoint P)
  nonempty : 0 < placedSemi P → points.Nonempty

variable {P : S ↪ Plane} {I : S → Type} [∀ s, Fintype (I s)]
    (φ : SitePoint P) (F : SiteSpectrum P)

def sitePrice (F : SiteSpectrum P) (X : SiteTensor I) :=
  if 0 < placedSemi P then sSup ((fun φ : SitePoint P => placedSemi P * bits (φ.value X)) ''
    F.points) else 0

def extendedPrice (F : SiteSpectrum P) (X : SiteTensor I) : EReal :=
  if X = 0 then ⊥ else (sitePrice F X : EReal)

theorem SitePoint.add (X Y : SiteTensor I) : φ.value (X+Y) ≤ φ.value X + φ.value Y := by
  rw [← merge_sites,← φ.direct]
  exact φ.mono _ _

theorem SitePoint.sum_bound {J : Type} (t : J → SiteTensor I) (u : Finset J) :
    φ.value (∑ j ∈ u, t j) ≤ ∑ j ∈ u, φ.value (t j) := by
  induction u using Finset.induction_on with
  | empty => simp [φ.zero]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (φ.add _ _).trans (add_le_add le_rfl ih)

theorem SitePoint.size_bound (X : SiteTensor I) : φ.value X ≤ (Fintype.card (Cells I) : ℝ) := by
  conv_lhs => rw [← (siteBasis I).sum_repr X]
  apply (φ.sum_bound _ _).trans
  calc
    _ ≤ ∑ _ : Cells I, (1:ℝ) := by
      apply sum_le_sum
      intro i _
      by_cases e : (siteBasis I).repr X i = 0
      · rw [e,zero_smul,φ.zero]; exact zero_le_one
      · exact (φ.simple i _ e).le
    _ = _ := by simp

theorem SitePoint.product_value (Y : LabelFamily S) :
    φ.value Y.tensor = (2:ℝ)^(Y.weight P / placedSemi P) := by
  rw [φ.multiply,LabelFamily.weight,sum_div,rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]
  exact prod_congr rfl fun i _ => φ.label Y i

theorem SitePoint.power_value (Y : LabelFamily S) (n : ℕ) :
    φ.value (Y.power n) = (2:ℝ)^(Y.powerWeight P n / placedSemi P) := by
  rw [φ.repeatLabel,φ.product_value,← rpow_mul_natCast (by norm_num : (0:ℝ)≤2),Y.power_weight]
  congr 1; ring

theorem site_power_price [Nonempty S] (Y : LabelFamily S) (n : ℕ) :
    sitePrice F (Y.power n) = n * Y.weight P := by
  unfold sitePrice
  split
  next hp =>
    have eq (φ : SitePoint P) : placedSemi P * bits (φ.value (Y.power n)) = n*Y.weight P := by
      rw [φ.power_value,Y.power_weight,bits,log_rpow (by norm_num)]
      field_simp [ln2pos.ne']
    simp_rw [eq]
    rw [(F.nonempty hp).image_const,csSup_singleton]
  next hp =>
    have hn : placedSemi P = 0 := le_antisymm (not_lt.mp hp) (placedSemi_nonneg P)
    rw [Y.zero_area P hn,mul_zero]

theorem site_size_bound [Nonempty S] (X : SiteTensor I) :
    sitePrice F X ≤ placedSemi P * B (Fintype.card (Cells I)) := by
  have b : 0 ≤ B (Fintype.card (Cells I)) := by
    rcases Nat.eq_zero_or_pos (Fintype.card (Cells I)) with e|h
    · simp [e,B,bits]
    · exact B_nn h
  have d := placedSemi_nonneg P
  unfold sitePrice
  split
  next h =>
    apply csSup_le ((F.nonempty h).image _)
    rintro _ ⟨φ,_,rfl⟩
    apply mul_le_mul_of_nonneg_left _ d
    by_cases hx : X = 0
    · simpa [hx,φ.zero,bits] using b
    · exact bits_mono (φ.pos _ hx) (φ.size_bound X)
  next => exact mul_nonneg d b
