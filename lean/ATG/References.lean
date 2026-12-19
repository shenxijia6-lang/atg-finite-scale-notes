import ATG.ModularPlane
import ATG.PlaneRestriction
import ATG.RelabelData

/-! Exactly the external clauses used from A, in dimension two over ℂ.
5.8 supplies a witness only through its existence. No local comparison
is required once these parameters are supplied. -/
namespace ATG
open Real Finset
open scoped Classical
noncomputable section

variable {S : Type} [Fintype S] [Nonempty S] (P : S ↪ Plane)
    {I : S → Type} [∀ s, Fintype (I s)]

def planeReal (P : S ↪ Plane) (X : SiteTensor I) := (allPlaneValue P X).toReal

theorem plane_ne_infinite (laws : PlanarLaws) (X : SiteTensor I) (ne : X ≠ 0) :
    allPlaneValue P X = ((sitePrice (laws.fullSpectrum P) X : ℝ) : EReal) := by
  rw [← laws.full_supremum,extendedPrice,if_neg ne]

theorem plane_price_eq (laws : PlanarLaws) (X : SiteTensor I) :
    planeReal P X = sitePrice (laws.fullSpectrum P) X := by
  unfold planeReal
  by_cases ne : X = 0
  · rw [← laws.full_supremum,extendedPrice,if_pos ne,EReal.toReal_bot,ne,sitePrice]
    split
    next hp =>
      simp only [SitePoint.zero,bits,log_zero,zero_div,mul_zero]
      rw [((laws.fullSpectrum P).nonempty hp).image_const,csSup_singleton]
    next => rfl
  · rw [plane_ne_infinite P laws X ne,EReal.toReal_coe]

def planeExcess (Y : LabelFamily S) (n : ℕ) (X : SiteTensor (Y.localPower n)) :=
  max 0 (planeReal P X - Y.powerWeight P n)

theorem plane_excess_eq (laws : PlanarLaws) (Y : LabelFamily S) (n : ℕ)
    (X : SiteTensor (Y.localPower n)) :
    planeExcess P Y n X = productExcess (laws.fullSpectrum P) Y n X := by
  rw [planeExcess,plane_price_eq P laws,productExcess]

theorem plane_zero_excess (laws : PlanarLaws) (Y : LabelFamily S) (n : ℕ) :
    planeExcess P Y n 0 = 0 := by rw [plane_excess_eq P laws,productExcess_zero]

/-- A 5.8, dimension two. -/
def Theorem58 : Prop := Nonempty ModularPlane

/-- A 8.1 on one independent product. The only grid conditions are on
the total approximant and the high error. -/
def Theorem81 : Prop :=
  Theorem58 → ∀ {S : Type} [Fintype S] [Nonempty S] (P : S ↪ Plane) (Y : LabelFamily S)
    (b q : ℕ) (Z G L : SiteTensor Y.localAt), 1 ≤ q → Y.tensor = Z + G + L →
    (∀ i, ∃ u : ℤ, siteCoeff _ Z i = (u:ℂ)/2^b) →
    (∀ i, ∃ g : ℤ, siteCoeff _ G i = (2:ℂ)^q*g) →
    let x := alpha (siteNorm L / siteNorm Y.tensor)
    let y := beta b q
    let w := Y.weight P
    let kL := max 0 (planeReal P L - w)
    let kG := max 0 (planeReal P G - w)
    0 < theta x y →
      theta x y * (w - planeReal P Z) ≤ x*kL+y*kG+placedSemi P*entropy x y ∧
      ∃ χ : ℝ, IsLeast (Set.range (fun o => Y.starSum P o - w)) χ ∧ kL ≤ χ ∧ kG ≤ χ

/-- Final clause of A 8.1, same product, arbitrary complex Z and L. -/
def Theorem81Complex : Prop :=
  Theorem58 → ∀ {S : Type} [Fintype S] [Nonempty S] (P : S ↪ Plane) (Y : LabelFamily S)
    (Z L : SiteTensor Y.localAt), Y.tensor = Z+L →
    let x := alpha (siteNorm L / siteNorm Y.tensor)
    let w := Y.weight P
    let kL := max 0 (planeReal P L - w)
    0 < theta x 0 →
      theta x 0 * (w - planeReal P Z) ≤ x*kL+placedSemi P*entropy x 0 ∧
      ∃ χ : ℝ, IsLeast (Set.range (fun o => Y.starSum P o - w)) χ ∧ kL ≤ χ

/-- A 8.3 on the original format, including singletons (A 2449–2459). -/
def Theorem83 : Prop :=
  Theorem58 → ∀ {S : Type} [Fintype S] [Nonempty S] (P : S ↪ Plane) (Y : LabelFamily S)
    (Z : SiteTensor Y.localAt),
    let γ := absoluteCosine (frobeniusVector Y.tensor) (frobeniusVector Z)
    0 < γ → Y.weight P ≤ planeReal P Z + placedSemi P * bits (γ^2)⁻¹

/-! The following power versions are *conclusions* of the relabelling
calculation. They are not additional comparison inputs. -/

/-- A 8.1, grid case, dyadic base and actual relative error. -/
def Powers81 : Prop :=
  Theorem58 → ∀ {S : Type} [Fintype S] [Nonempty S] (P : S ↪ Plane)
    {Y : LabelFamily S} {n b q : ℕ} (A : ProductError Y n b q), 1 ≤ q →
    let x := alpha A.rel
    let y := beta b q
    let w := Y.powerWeight P n
    let kL := planeExcess P Y n A.L
    let kG := planeExcess P Y n A.G
    0 < theta x y →
      theta x y * (w - planeReal P A.Z) ≤ x*kL+y*kG+placedSemi P*entropy x y ∧
      ∃ χ : ℝ, IsLeast (Set.range (Y.starCost P n)) χ ∧ kL ≤ χ ∧ kG ≤ χ

/-- Last clause of A 8.1, without the grid assumption. -/
def Powers81Complex : Prop :=
  Theorem58 → ∀ {S : Type} [Fintype S] [Nonempty S] (P : S ↪ Plane) (Y : LabelFamily S)
    (n : ℕ) (Z L : SiteTensor (Y.localPower n)), Y.power n = Z+L →
    let x := alpha (siteNorm L / siteNorm (Y.power n))
    let kL := planeExcess P Y n L
    0 < theta x 0 →
      theta x 0 * (Y.powerWeight P n - planeReal P Z) ≤
        x*kL+placedSemi P*entropy x 0 ∧
      ∃ χ : ℝ, IsLeast (Set.range (Y.starCost P n)) χ ∧ kL ≤ χ

/-- A 8.3 including the singleton extension in the same section. -/
def Powers83 : Prop :=
  Theorem58 → ∀ {S : Type} [Fintype S] [Nonempty S] (P : S ↪ Plane) (Y : LabelFamily S)
    (n : ℕ) (Z : SiteTensor (Y.localPower n)),
    let γ := absoluteCosine (frobeniusVector (Y.power n)) (frobeniusVector Z)
    0 < γ → Y.powerWeight P n ≤ planeReal P Z + placedSemi P * bits (γ^2)⁻¹

theorem repeated_price (Y : LabelFamily S) (n : ℕ) (X : SiteTensor (Y.localPower n)) :
    planeReal P (repeatMap Y n X) = planeReal P X := by
  rw [planeReal,planeReal,repeatMap,relabelSites_evaluation]

theorem lift81 (comp : Theorem81) : Powers81 := by
  intro flat S _ _ P Y n b q A hq
  have eq : (Y.repeated n).tensor =
      repeatMap Y n A.Z + repeatMap Y n A.G + repeatMap Y n A.L := by
    rw [← repeatMap_target,A.sum,map_add,map_add]
  have g (i) : ∃ u : ℤ, siteCoeff _ (repeatMap Y n A.Z) i = (u:ℂ)/2^b := by
    rw [repeatMap,relabelSites_coeff]
    exact A.grid _
  have u (i) : ∃ z : ℤ, siteCoeff _ (repeatMap Y n A.G) i = (2:ℂ)^q*z := by
    rw [repeatMap,relabelSites_coeff]
    exact A.large _
  have v := comp flat P (Y.repeated n) b q _ _ _ hq eq g u
  dsimp only at v
  rw [repeated_star,repeated_weight,repeated_norm,repeatMap_norm,
    repeated_price,repeated_price,repeated_price] at v
  exact v

theorem lift81_complex (comp : Theorem81Complex) : Powers81Complex := by
  intro flat S _ _ P Y n Z L eq
  have e : (Y.repeated n).tensor = repeatMap Y n Z + repeatMap Y n L := by
    rw [← repeatMap_target,eq,map_add]
  have v := comp flat P (Y.repeated n) _ _ e
  dsimp only at v
  rw [repeated_star,repeated_weight,repeated_norm,repeatMap_norm,repeated_price,repeated_price] at v
  exact v

theorem lift83 (comp : Theorem83) : Powers83 := by
  intro flat S _ _ P Y n Z
  have v := comp flat P (Y.repeated n) (repeatMap Y n Z)
  dsimp only at v
  rw [repeated_weight,repeated_cosine,repeated_price] at v
  exact v

theorem specialize81 (ordinary : PlanarLaws) (flat : Theorem58) (comp : Theorem81)
    {Y : LabelFamily S} {n b q : ℕ} (A : ProductError Y n b q) :
    Comparison81Product (ordinary.fullSpectrum P) A := by
  intro hq _ x y w kL kG ht
  have v := lift81 comp flat P A hq ht
  rw [plane_excess_eq P ordinary,plane_excess_eq P ordinary,plane_price_eq P ordinary] at v
  exact v

theorem specialize81_complex (ordinary : PlanarLaws) (flat : Theorem58) (comp : Theorem81Complex)
    (Y : LabelFamily S) (n : ℕ) :
    Comparison81ProductComplex (ordinary.fullSpectrum P) Y n := by
  intro Z L _ eq x kL ht
  have v := lift81_complex comp flat P Y n Z L eq ht
  rw [plane_excess_eq P ordinary,plane_price_eq P ordinary] at v
  exact v

theorem specialize83 (ordinary : PlanarLaws) (flat : Theorem58) (comp : Theorem83)
    (Y : LabelFamily S) (n : ℕ) :
    Comparison83Product (ordinary.fullSpectrum P) Y n := by
  intro Z γ hg
  have v := lift83 comp flat P Y n Z hg
  rw [plane_price_eq P ordinary] at v
  exact v

