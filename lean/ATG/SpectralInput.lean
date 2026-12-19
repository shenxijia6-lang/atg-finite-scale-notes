import ATG.SiteSpectrum

/-! Derive the positivity field from a nonzero coordinate and the
ordinary laws of A 1.1. The normalization on a single label can be
supplied in logarithmic form. -/
namespace ATG
open Real Finset
open scoped Classical
noncomputable section

def selectColumn {X : Type} [Fintype X] (i : X) : Vec X →ₗ[ℂ] Vec X :=
  fromColumns fun j => if j = i then basisVec i else 0

variable {S : Type} [Fintype S] {I : S → Type} [∀ s, Fintype (I s)]

theorem select_cell (w : Cells I) (T : SiteTensor I) :
    atSites (fun s => selectColumn (w s)) T = siteCoeff _ T w • siteBasis I w := by
  conv_lhs => rw [← (siteBasis I).sum_equivFun T]
  rw [map_sum,sum_eq_single w]
  · simp only [map_smul,siteBasis_pure,atSites,PiTensorProduct.map_tprod,selectColumn,
      columns_basis,if_true,siteCoeff]
  · intro v _ hv
    obtain ⟨s,hs⟩ := Function.ne_iff.mp hv
    rw [map_smul,siteBasis_pure,atSites,PiTensorProduct.map_tprod]
    rw [MultilinearMap.map_coord_zero _ s (by simp [selectColumn,hs]),smul_zero]
  · simp

theorem positive_from_cells (f : SiteTensor I → ℝ)
    (simple : ∀ (w : Cells I) (c : ℂ), c ≠ 0 → f (c • siteBasis I w) = 1)
    (mono : ∀ (A : ∀ s, Vec (I s) →ₗ[ℂ] Vec (I s)) (T : SiteTensor I), f (atSites A T) ≤ f T)
    (T : SiteTensor I) (ne : T ≠ 0) : 1 ≤ f T := by
  have e : siteCoeff I T ≠ 0 := by rwa [EmbeddingLike.map_ne_zero_iff]
  obtain ⟨w,h⟩ := Function.ne_iff.mp e
  have u := mono (fun s => selectColumn (w s)) T
  rwa [select_cell,simple _ _ h] at u

theorem exp_price {φ Δ w : ℝ} (p : 0 < φ) (d : 0 < Δ)
    (price : Δ * bits φ = w) : (2:ℝ)^(w/Δ) = φ := by
  rw [← price,mul_div_cancel_left₀ _ d.ne',bits,rpow_def_of_pos (by norm_num : (0:ℝ)<2),
    mul_div_cancel₀ _ ln2pos.ne',exp_log p]

theorem LabelFamily.tensor_nonzero (Y : LabelFamily S) : Y.tensor ≠ 0 := by
  intro e
  have t : 0 < siteNorm Y.tensor := by
    rw [tensor,supported_norm]
    have := Y.choice_pos
    positivity
  rw [e] at t
  simp [siteNorm] at t

def sitePoint_of_laws {P : S ↪ Plane} (hp : 0 < placedSemi P)
    (value : ∀ {I : S → Type} [∀ s, Fintype (I s)], SiteTensor I → ℝ)
    (zero : ∀ {I : S → Type} [∀ s, Fintype (I s)], value (0 : SiteTensor I) = 0)
    (simple : ∀ {I : S → Type} [∀ s, Fintype (I s)] (w : Cells I) (c : ℂ),
      c ≠ 0 → value (c • siteBasis I w) = 1)
    (mono : ∀ {I J : S → Type} [∀ s, Fintype (I s)] [∀ s, Fintype (J s)]
      (A : ∀ s, Vec (I s) →ₗ[ℂ] Vec (J s)) (X : SiteTensor I), value (atSites A X) ≤ value X)
    (direct : ∀ {I : S → Type} [∀ s, Fintype (I s)] (X Y : SiteTensor I),
      value (tagSum X Y) = value X + value Y)
    (label : ∀ (Y : LabelFamily S) (i : Fin Y.count),
      placedSemi P * bits (value (Y.single i).tensor) = Y.weights P i)
    (multiply : ∀ Y : LabelFamily S, value Y.tensor = ∏ i, value (Y.single i).tensor)
    (rep : ∀ (Y : LabelFamily S) (n : ℕ), value (Y.power n) = (value Y.tensor)^n) :
    SitePoint P where
  value := value
  zero := zero
  simple := simple
  mono := mono
  direct := direct
  multiply := multiply
  repeatLabel := rep
  pos X h := zero_lt_one.trans_le (positive_from_cells value simple mono X h)
  label Y i := (exp_price (zero_lt_one.trans_le
    (positive_from_cells value simple mono _ (Y.single i).tensor_nonzero)) hp (label Y i)).symm
