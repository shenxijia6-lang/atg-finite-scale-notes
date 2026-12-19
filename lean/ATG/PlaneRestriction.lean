import ATG.PlaneScale

/-! Taking the restrictions of every compatible system on the whole
plane. Only (D_I) prices and nonemptiness are supplied by A 1.1. -/
namespace ATG
open Real Finset
open scoped Classical
noncomputable section

variable {S : Type} [Fintype S] [Nonempty S] {P : S ↪ Plane}
    (laws : PlanarLaws) (H : CompatiblePlane ℂ)

def PlanarLaws.restrict (laws : PlanarLaws) (H : CompatiblePlane ℂ)
    (P : S ↪ Plane) (p : 0 < placedSemi P) : SitePoint P := by
  let φ := H.point P p
  refine sitePoint_of_laws p (fun {_} [_] X => φ.value (siteCoeff _ X)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro I _
    rw [map_zero,φ.zero]
  · intro I _ w c hc
    rw [array_cell]
    exact φ.cell w hc
  · intro I J _ _ A X
    rw [arrayAct_coeff]
    exact φ.mono _ _
  · intro I _ X Y
    rw [array_direct]
    exact φ.add _ _
  · intro Y i
    have t := laws.one_label H P p Y i
    rw [laws.normalization] at t
    rw [LabelFamily.array_eq]
    exact t
  · exact fun Y => φ.tensor_value Y
  · exact fun Y n => φ.powers Y n

def PlanarLaws.fullSpectrum (laws : PlanarLaws) (P : S ↪ Plane) : SiteSpectrum P where
  points := {φ | ∃ p : 0 < placedSemi P, ∃ H : CompatiblePlane ℂ, laws.restrict H P p = φ}
  nonempty p := by
    obtain ⟨H⟩ := laws.inhabited
    exact ⟨laws.restrict H P p,p,H,rfl⟩

variable {I : S → Type} [∀ s, Fintype (I s)]

theorem PlanarLaws.restrict_value (laws : PlanarLaws) (H : CompatiblePlane ℂ)
    (p : 0 < placedSemi P) (X : SiteTensor I) :
    (laws.restrict H P p).value X = (H.point P p).value (siteCoeff _ X) := rfl

theorem PlanarLaws.restrict_evaluation (laws : PlanarLaws) (H : CompatiblePlane ℂ)
    (p : 0 < placedSemi P) (X : SiteTensor I) (nz : X ≠ 0) :
    H.evaluate P (siteCoeff _ X) =
      ((placedSemi P * bits ((laws.restrict H P p).value X) : ℝ) : EReal) := by
  have n : siteCoeff _ X ≠ 0 := EmbeddingLike.map_ne_zero_iff.mpr nz
  rw [PlaneValues.evaluate,if_neg n,dif_pos p,laws.normalization,laws.restrict_value]

omit [Nonempty S] in
theorem site_value_bound (p : 0 < placedSemi P) (X : SiteTensor I)
    (nz : X ≠ 0) (φ : SitePoint P) :
    placedSemi P * bits (φ.value X) ≤ placedSemi P * B (Fintype.card (Cells I)) :=
  mul_le_mul_of_nonneg_left (bits_mono (φ.pos X nz) (φ.size_bound X)) p.le

theorem real_sup_as_extended {s : Set ℝ} (ne : s.Nonempty) (bd : BddAbove s) :
    ((sSup s : ℝ) : EReal) = ⨆ x ∈ s, (x : EReal) := by
  refine le_antisymm ?_ ?_
  case refine_2 =>
    apply iSup₂_le
    exact fun x hx => EReal.coe_le_coe (le_csSup bd hx)
  generalize eq : (⨆ x ∈ s, (x : EReal)) = y
  have bound (x : ℝ) (hx : x ∈ s) : (x : EReal) ≤ y := by
    rw [← eq]
    exact le_iSup₂_of_le x hx le_rfl
  clear eq
  induction y using EReal.rec with
  | bot =>
    obtain ⟨x,hx⟩ := ne
    exact False.elim (not_le.mpr (EReal.bot_lt_coe x) (bound x hx))
  | coe c => exact EReal.coe_le_coe (csSup_le ne fun x hx => EReal.coe_le_coe_iff.mp (bound x hx))
  | top => exact le_top

def allPlaneValue (P : S ↪ Plane) (X : SiteTensor I) : EReal :=
  ⨆ H : CompatiblePlane ℂ, H.evaluate P (siteCoeff _ X)

theorem PlanarLaws.full_supremum (laws : PlanarLaws) (P : S ↪ Plane) (X : SiteTensor I) :
    extendedPrice (laws.fullSpectrum P) X = allPlaneValue P X := by
  haveI : Nonempty (CompatiblePlane ℂ) := laws.inhabited
  unfold extendedPrice allPlaneValue
  by_cases nz : X = 0
  · simp [nz,PlaneValues.evaluate]
  have a : siteCoeff _ X ≠ 0 := EmbeddingLike.map_ne_zero_iff.mpr nz
  rw [if_neg nz,sitePrice]
  split
  next p =>
    let F := laws.fullSpectrum P
    let f := fun φ : SitePoint P => placedSemi P * bits (φ.value X)
    have bd : BddAbove (f '' F.points) :=
      ⟨_,by rintro _ ⟨φ,_,rfl⟩; exact site_value_bound p X nz φ⟩
    rw [real_sup_as_extended ((F.nonempty p).image f) bd]
    apply le_antisymm
    · apply iSup₂_le
      rintro _ ⟨φ,⟨_,H,rfl⟩,rfl⟩
      exact (laws.restrict_evaluation H p X nz).ge.trans
        (le_iSup (fun H : CompatiblePlane ℂ => H.evaluate P (siteCoeff _ X)) H)
    · apply iSup_le
      intro H
      rw [laws.restrict_evaluation H p X nz]
      exact le_iSup₂_of_le (f (laws.restrict H P p)) ⟨_,⟨p,H,rfl⟩,rfl⟩ le_rfl
  next p => simp [PlaneValues.evaluate,a,p]

