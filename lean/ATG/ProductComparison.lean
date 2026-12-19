import ATG.ProductError

/-! A, Theorem 8.1 with its common geometric majorant, evaluated at
one product and one decomposition. The same specialization of 1.1
follows in Lean. -/
namespace ATG
open Filter Topology Real
open scoped Classical
noncomputable section

variable {S : Type} [Fintype S] {P : S ↪ Plane} (F : SiteSpectrum P)
    {Y : LabelFamily S} {n b q : ℕ} (A : ProductError Y n b q)

def productExcess (Y : LabelFamily S) (n : ℕ) (X : SiteTensor (Y.localPower n)) :=
  max 0 (sitePrice F X - Y.powerWeight P n)

theorem productExcess_zero (Y : LabelFamily S) (n : ℕ) :
    productExcess F Y n 0 = 0 := by
  have h : sitePrice F (0 : SiteTensor (Y.localPower n)) = 0 := by
    unfold sitePrice
    split
    next hp =>
      simp only [SitePoint.zero,bits,log_zero,zero_div,mul_zero]
      rw [(F.nonempty hp).image_const,csSup_singleton]
    next => rfl
  unfold productExcess
  rw [h,Y.power_weight]
  exact max_eq_left (sub_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (Y.weight_nonneg P)))

def Comparison81Product : Prop :=
  1 ≤ q → A.Z ≠ 0 →
    let x := alpha A.rel
    let y := beta b q
    let w := Y.powerWeight P n
    let kL := productExcess F Y n A.L
    let kG := productExcess F Y n A.G
    0 < theta x y →
      theta x y * (w - sitePrice F A.Z) ≤ x*kL+y*kG+placedSemi P*entropy x y ∧
      ∃ χ : ℝ, IsLeast (Set.range (Y.starCost P n)) χ ∧ kL ≤ χ ∧ kG ≤ χ

variable [Nonempty S]

theorem comparison11_product (external : Comparison81Product F A) (hq : 1 ≤ q)
    (ht : 0 < theta (alpha A.rel) (beta b q)) :
    let x := alpha A.rel
    let y := beta b q
    theta x y * (Y.powerWeight P n - sitePrice F A.Z) ≤
      (x+y)*placedDiameter P*B (Fintype.card (Cells (Y.localPower n))) + placedSemi P*B 3 := by
  obtain ⟨lo,χ,hχ,l,g⟩ := external hq (A.nonzero hq (A.rel_small ht)) ht
  obtain ⟨s⟩ := ‹Nonempty S›
  have est := (hχ.2 (Set.mem_range_self (f := Y.starCost P n) (P s))).trans
    (Y.power_star_le P n s)
  have u := alpha_nonneg A.rel_nonneg
  have v := beta_nonneg b q
  apply lo.trans
  apply add_le_add _ (mul_le_mul_of_nonneg_left (entropy_bound u v ht.le) (placedSemi_nonneg P))
  rw [mul_assoc,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (l.trans est) u)
    (mul_le_mul_of_nonneg_left (g.trans est) v)

theorem comparison11_supremum (external : Comparison81Product F A) (hq : 1 ≤ q)
    (ht : 0 < theta (alpha A.rel) (beta b q)) :
    let x := alpha A.rel
    let y := beta b q
    theta x y * (sitePrice F (Y.power n) - sitePrice F A.Z) ≤
      (x+y)*placedDiameter P*B (Y.allCount^n) + placedSemi P*B 3 := by
  simpa only [Y.power_count,Y.power_weight,site_power_price] using
    comparison11_product F A external hq ht
