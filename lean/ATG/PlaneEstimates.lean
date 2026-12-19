import ATG.References

/-! Shared labels on an arbitrary finite support. Theorem numbers refer
to A. The conclusions compare the literal supremum on the entire plane. -/
namespace ATG
open Real Finset Filter Topology
open scoped Classical
noncomputable section

variable {S : Type} [Fintype S] [Nonempty S] (P : S ↪ Plane) (Y : LabelFamily S)

theorem ordinary_product (laws : PlanarLaws) (H : CompatiblePlane ℂ) :
    H.evaluate P (siteCoeff _ Y.tensor) = (Y.weight P : EReal) := by
  by_cases hp : 0 < placedSemi P
  · rw [laws.restrict_evaluation H hp _ Y.tensor_nonzero,SitePoint.product_value,
      bits,log_rpow (by norm_num)]
    apply EReal.coe_eq_coe_iff.mpr
    field_simp [ln2pos.ne']
  · have nz : siteCoeff _ Y.tensor ≠ 0 := EmbeddingLike.map_ne_zero_iff.mpr Y.tensor_nonzero
    rw [PlaneValues.evaluate,if_neg nz,dif_neg hp,
      Y.zero_area P (le_antisymm (not_lt.mp hp) (placedSemi_nonneg P)),EReal.coe_zero]

theorem plane_target (laws : PlanarLaws) :
    allPlaneValue P Y.tensor = (Y.weight P : EReal) := by
  haveI : Nonempty (CompatiblePlane ℂ) := laws.inhabited
  unfold allPlaneValue
  simp_rw [ordinary_product P Y laws]
  exact iSup_const

theorem plane_power (laws : PlanarLaws) (n : ℕ) :
    allPlaneValue P (Y.power n) = ((n*Y.weight P : ℝ) : EReal) := by
  have nz : Y.power n ≠ 0 := by
    intro e
    have t := Y.power_norm_pos n
    rw [e] at t
    simp [siteNorm] at t
  rw [plane_ne_infinite P laws _ nz,site_power_price]

theorem plane_terms (laws : PlanarLaws) {I : S → Type} [∀ s, Fintype (I s)]
    {k m : ℕ} (t : Fin k → WireTerm I) (hk : 1 ≤ k) (hkm : k ≤ m)
    {C : ℝ} (price : ∀ i, (t i).cost P ≤ C) :
    allPlaneValue P (∑ i, (t i).output) ≤ ((C + placedSemi P * B m : ℝ) : EReal) := by
  rw [← laws.full_supremum,extendedPrice]
  split
  · exact bot_le
  · exact EReal.coe_le_coe (product_sum_price _ t hk hkm price)

variable {Y : LabelFamily S}

theorem plane11 (laws : PlanarLaws) (flat : Theorem58) (comp : Theorem81)
    {n b q : ℕ} (A : ProductError Y n b q) (hq : 1 ≤ q)
    (ht : 0 < theta (alpha A.rel) (beta b q)) :
    let x := alpha A.rel
    let y := beta b q
    theta x y * (planeReal P (Y.power n) - planeReal P A.Z) ≤
      (x+y)*placedDiameter P*B (Y.allCount^n) + placedSemi P*B 3 := by
  dsimp only
  rw [plane_price_eq P laws,plane_price_eq P laws]
  exact comparison11_supremum _ A (specialize81 P laws flat comp A) hq ht

variable {b q m k : ℕ → ℕ} (A : ∀ n, ProductError Y n (b n) (q n))

theorem plane_per_copy (laws : PlanarLaws) (flat : Theorem58) (comp : Theorem81)
    (hq : ∀ᶠ n in atTop, 1 ≤ q n)
    (ratio : Tendsto (fun n => (b n:ℝ) / q n) atTop (𝓝 0))
    (small : Tendsto (fun n => siteNorm (A n).L / (siteNorm Y.tensor)^n) atTop (𝓝 0)) :
    (Y.weight P : EReal) ≤ liminf (fun n => allPlaneValue P (A n).Z / n) atTop := by
  simp_rw [← laws.full_supremum]
  exact (per_copy_product _ A (Eventually.of_forall (fun n => specialize81 P laws flat comp (A n)))
    hq ratio small).2.2

theorem plane_maximum (laws : PlanarLaws) (flat : Theorem58) (comp : Theorem81)
    (hq : ∀ᶠ n in atTop, 1 ≤ q n)
    (ratio : Tendsto (fun n => (b n:ℝ) / q n) atTop (𝓝 0))
    (small : Tendsto (fun n => siteNorm (A n).L / (siteNorm Y.tensor)^n) atTop (𝓝 0))
    (t : ∀ n, Fin (k n) → WireTerm (Y.localPower n))
    (rep : ∀ᶠ n in atTop, k n ≤ m n ∧ (∑ i, (t n i).output) = (A n).Z)
    (terms : Tendsto (fun n => B (m n) / (n:ℝ)) atTop (𝓝 0)) :
    ∃ loss : ℕ → ℝ, Tendsto (fun n => loss n/n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∃ i : Fin (k n),
        IsGreatest (Set.range (fun j => (t n j).cost P)) ((t n i).cost P) ∧
        n*Y.weight P - loss n ≤ (t n i).cost P :=
  per_copy_product_maximum _ A (Eventually.of_forall (fun n => specialize81 P laws flat comp (A n)))
    hq ratio small t rep terms

