import ATG.ComplexLine
import ATG.FixedProduct

/-! §1.2, unrestricted complex approximations with no congruence error.
No grid hypotheses occur. The correlation estimate and the complex
clause of 8.1 have separate parameters. -/
namespace ATG
open Real Finset
open scoped Classical
noncomputable section

variable {S : Type} [Fintype S] {I : S → Type} [∀ s, Fintype (I s)]

def frobeniusVector (X : SiteTensor I) : EuclideanSpace ℂ (Cells I) :=
  WithLp.toLp 2 (siteCoeff _ X)

theorem frobeniusVector_norm (X : SiteTensor I) : ‖frobeniusVector X‖ = siteNorm X := by
  rw [EuclideanSpace.norm_eq]
  rfl

theorem frobeniusVector_sub (X Z : SiteTensor I) :
    frobeniusVector (X-Z) = frobeniusVector X - frobeniusVector Z := by
  ext w
  simp [frobeniusVector]

theorem complex_projection {X Z L : SiteTensor I} (hx : 0 < siteNorm X)
    (eq : X = Z+L) (hs : siteNorm L / siteNorm X < 1) :
    let V := frobeniusVector X
    let W := frobeniusVector Z
    Z ≠ 0 ∧ ‖V - (ℂ ∙ W).starProjection V‖ ≤ siteNorm L ∧
      1 - (siteNorm L / siteNorm X)^2 ≤ absoluteCosine V W ^ 2 ∧
      0 < absoluteCosine V W := by
  intro V W
  have p : 0 < ‖V‖ := (frobeniusVector_norm X).symm ▸ hx
  have h : ‖V-W‖ = siteNorm L := by
    rw [← frobeniusVector_sub,frobeniusVector_norm,eq,add_sub_cancel_left]
  have q : ‖V-W‖ ≤ (siteNorm L / siteNorm X) * ‖V‖ := by
    rw [h,frobeniusVector_norm,div_mul_cancel₀ _ hx.ne']
  obtain ⟨nz,_,c⟩ := project_cosine p hs q
  refine ⟨fun e => nz (by simp [W,e,frobeniusVector]),(line_nearest V W).trans_eq h,c,?_⟩
  have nn : 0 ≤ siteNorm L / siteNorm X := by unfold siteNorm; positivity
  have nn' : 0 ≤ absoluteCosine V W := by unfold absoluteCosine; positivity
  nlinarith

variable {P : S ↪ Plane} (F : SiteSpectrum P) (Y : LabelFamily S) (n : ℕ)

def Comparison83Product :=
  ∀ Z : SiteTensor (Y.localPower n),
    let γ := absoluteCosine (frobeniusVector (Y.power n)) (frobeniusVector Z)
    0 < γ → Y.powerWeight P n ≤ sitePrice F Z + placedSemi P * bits (γ^2)⁻¹

def Comparison81ProductComplex :=
  ∀ Z L : SiteTensor (Y.localPower n), Z ≠ 0 → Y.power n = Z+L →
    let x := alpha (siteNorm L / siteNorm (Y.power n))
    let kL := productExcess F Y n L
    0 < theta x 0 →
      theta x 0 * (Y.powerWeight P n - sitePrice F Z) ≤
        x*kL+placedSemi P*entropy x 0 ∧
      ∃ χ : ℝ, IsLeast (Set.range (Y.starCost P n)) χ ∧ kL ≤ χ

variable [Nonempty S] {Z L : SiteTensor (Y.localPower n)}

theorem product_cosine_lower (external : Comparison83Product F Y n)
    (eq : Y.power n = Z+L) (hs : siteNorm L / siteNorm (Y.power n) < 1) :
    let e := siteNorm L / siteNorm (Y.power n)
    Y.powerWeight P n + placedSemi P * bits (1-e^2) ≤ sitePrice F Z := by
  intro e
  let γ := absoluteCosine (frobeniusVector (Y.power n)) (frobeniusVector Z)
  obtain ⟨_,_,c,p⟩ := complex_projection (Y.power_norm_pos n) eq hs
  have h : Y.powerWeight P n ≤ sitePrice F Z + placedSemi P * bits (γ^2)⁻¹ :=
    external Z p
  have t : 0 ≤ e := by unfold e siteNorm; positivity
  have u : 0 < 1-e^2 := by change e < 1 at hs; nlinarith
  have b := mul_le_mul_of_nonneg_left (bits_mono u (show 1-e^2 ≤ γ^2 from c))
    (placedSemi_nonneg P)
  rw [show bits (γ^2)⁻¹ = -bits (γ^2) by rw [bits,log_inv,neg_div,bits]] at h
  linarith

omit [Nonempty S] in
theorem product_complex_lower (external : Comparison81ProductComplex F Y n)
    (eq : Y.power n = Z+L) (ht : 0 < theta (alpha (siteNorm L / siteNorm (Y.power n))) 0)
    (o : Plane) :
    let x := alpha (siteNorm L / siteNorm (Y.power n))
    theta x 0 * (Y.powerWeight P n - sitePrice F Z) ≤
      x * Y.starCost P n o + placedSemi P*entropy x 0 := by
  have small : siteNorm L / siteNorm (Y.power n) < 1 := by
    by_contra! e
    have b := alpha_mono zero_le_one e
    have w : alpha 1 = 2 := by
      rw [alpha,show (1:ℝ)+3*1 = 2*2 by norm_num,bits_mul (by norm_num) (by norm_num)]
      have t : bits 2 = 1 := by rw [bits,div_self ln2pos.ne']
      rw [t]; norm_num
    unfold theta at ht
    linarith
  have nz := (complex_projection (Y.power_norm_pos n) eq small).1
  obtain ⟨h,χ,c,b⟩ := external Z L nz eq ht
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left
    (b.trans (c.2 (Set.mem_range_self o))) (alpha_nonneg (by unfold siteNorm; positivity))) le_rfl)
