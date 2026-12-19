import ATG.ProductComparison
import ATG.WireFamily

/-! Fixed placement, fixed product. The first conclusion has no family
of wire terms. The subexponential term count enters only the second. -/
namespace ATG
open Real Filter Topology Finset
open scoped Classical
noncomputable section

variable {S : Type} [Fintype S] [Nonempty S] {P : S ↪ Plane} (F : SiteSpectrum P)
    {Y : LabelFamily S} {b q m k : ℕ → ℕ} (A : ∀ n, ProductError Y n (b n) (q n))

-- A (1.1) alone suffices here. The version below also derives (1.1)
-- from 8.1 with the minimum over centers.
theorem fixed_product_from_11
    (finite : FixedEstimate (Y.weight P) (placedDiameter P) (placedSemi P) Y.allCount
      b q (fun n => siteNorm (A n).L / (siteNorm Y.tensor)^n) (fun n => sitePrice F (A n).Z))
    (hq : ∀ᶠ n in atTop, 1 ≤ q n)
    (ratio : Tendsto (fun n => (b n:ℝ) / q n) atTop (𝓝 0))
    (small : Tendsto (fun n => siteNorm (A n).L / (siteNorm Y.tensor)^n) atTop (𝓝 0)) :
    PerCopyBound (Y.weight P) (fun n => sitePrice F (A n).Z) ∧
    Y.weight P ≤ liminf (fun n => sitePrice F (A n).Z / n) atTop ∧
    (Y.weight P : EReal) ≤ liminf (fun n => extendedPrice F (A n).Z / n) atTop := by
  have per := fixed_estimate_limit hq ratio small finite
  refine ⟨per,per.real_liminf (isBoundedUnder_of_eventually_le
    (a := placedSemi P * B Y.allCount) ?_),?_⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have u := site_size_bound F (A n).Z
    rw [Y.power_count,B_pow] at u
    rw [div_le_iff₀ (by positivity : (0:ℝ) < n)]
    linarith
  · refine per.extended_liminf.trans_eq (liminf_congr ?_)
    filter_upwards [hq,small.eventually (gt_mem_nhds zero_lt_one)] with n hn hs
    have ne := (A n).nonzero hn (by rwa [ProductError.rel_eq])
    rw [extendedPrice,if_neg ne,EReal.coe_div,EReal.coe_natCast]

theorem per_copy_product
    (external : ∀ᶠ n in atTop, Comparison81Product F (A n))
    (hq : ∀ᶠ n in atTop, 1 ≤ q n)
    (ratio : Tendsto (fun n => (b n:ℝ) / q n) atTop (𝓝 0))
    (small : Tendsto (fun n => siteNorm (A n).L / (siteNorm Y.tensor)^n) atTop (𝓝 0)) :
    PerCopyBound (Y.weight P) (fun n => sitePrice F (A n).Z) ∧
    Y.weight P ≤ liminf (fun n => sitePrice F (A n).Z / n) atTop ∧
    (Y.weight P : EReal) ≤ liminf (fun n => extendedPrice F (A n).Z / n) atTop := by
  have finite : FixedEstimate (Y.weight P) (placedDiameter P) (placedSemi P) Y.allCount
      b q (fun n => siteNorm (A n).L / (siteNorm Y.tensor)^n) (fun n => sitePrice F (A n).Z) := by
    filter_upwards [external,hq] with n ext h
    have l := comparison11_supremum F (A n) ext h
    simp only [site_power_price,ProductError.rel_eq] at l
    exact l
  exact fixed_product_from_11 F A finite hq ratio small

theorem product_maximum_from_bound
    (per : PerCopyBound (Y.weight P) (fun n => sitePrice F (A n).Z))
    (hq : ∀ᶠ n in atTop, 1 ≤ q n)
    (small : Tendsto (fun n => siteNorm (A n).L / (siteNorm Y.tensor)^n) atTop (𝓝 0))
    (t : ∀ n, Fin (k n) → WireTerm (Y.localPower n))
    (rep : ∀ᶠ n in atTop, k n ≤ m n ∧ (∑ i, (t n i).output) = (A n).Z)
    (terms : Tendsto (fun n => B (m n) / (n:ℝ)) atTop (𝓝 0)) :
    ∃ loss : ℕ → ℝ, Tendsto (fun n => loss n/n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∃ i : Fin (k n),
        IsGreatest (Set.range (fun j => (t n j).cost P)) ((t n i).cost P) ∧
        n*Y.weight P - loss n ≤ (t n i).cost P := by
  let C := fun n => sSup (Set.range (fun j => (t n j).cost P))
  have priced : ∀ᶠ n in atTop, sitePrice F (A n).Z ≤ C n + placedSemi P * B (m n) ∧
      IsGreatest (Set.range (fun j => (t n j).cost P)) (C n) := by
    filter_upwards [rep,hq,small.eventually (gt_mem_nhds zero_lt_one)] with n hn qn sn
    have nz := (A n).nonzero qn (by rwa [ProductError.rel_eq])
    have hk : 1 ≤ k n := by
      by_contra! e
      haveI : IsEmpty (Fin (k n)) := ⟨fun i => by have := i.isLt; omega⟩
      exact nz (hn.2.symm.trans (by simp))
    haveI : NeZero (k n) := ⟨(show 0 < k n from hk).ne'⟩
    obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => (t n j).cost P) univ_nonempty
    have top : IsGreatest (Set.range (fun j => (t n j).cost P)) ((t n i).cost P) :=
      ⟨⟨i,rfl⟩,by rintro _ ⟨j,rfl⟩; exact hi j (mem_univ _)⟩
    have c : C n = (t n i).cost P := top.csSup_eq
    rw [c,← hn.2]
    exact ⟨product_sum_price F (t n) hk hn.1 (fun j => hi j (mem_univ _)),top⟩
  obtain ⟨loss,o,ev⟩ := per.maximum (priced.mono fun _ h => h.1) terms
  refine ⟨loss,o,?_⟩
  filter_upwards [priced,ev] with n hn e
  obtain ⟨i,hi⟩ := hn.2.1
  change (t n i).cost P = C n at hi
  refine ⟨i,?_⟩
  rw [hi]
  exact ⟨hn.2,e⟩

theorem product_maximum_from_11
    (finite : FixedEstimate (Y.weight P) (placedDiameter P) (placedSemi P) Y.allCount
      b q (fun n => siteNorm (A n).L / (siteNorm Y.tensor)^n) (fun n => sitePrice F (A n).Z))
    (hq : ∀ᶠ n in atTop, 1 ≤ q n)
    (ratio : Tendsto (fun n => (b n:ℝ) / q n) atTop (𝓝 0))
    (small : Tendsto (fun n => siteNorm (A n).L / (siteNorm Y.tensor)^n) atTop (𝓝 0))
    (t : ∀ n, Fin (k n) → WireTerm (Y.localPower n))
    (rep : ∀ᶠ n in atTop, k n ≤ m n ∧ (∑ i, (t n i).output) = (A n).Z)
    (terms : Tendsto (fun n => B (m n) / (n:ℝ)) atTop (𝓝 0)) :
    ∃ loss : ℕ → ℝ, Tendsto (fun n => loss n/n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∃ i : Fin (k n),
        IsGreatest (Set.range (fun j => (t n j).cost P)) ((t n i).cost P) ∧
        n*Y.weight P - loss n ≤ (t n i).cost P := by
  exact product_maximum_from_bound F A (fixed_product_from_11 F A finite hq ratio small).1
    hq small t rep terms

theorem per_copy_product_maximum
    (external : ∀ᶠ n in atTop, Comparison81Product F (A n))
    (hq : ∀ᶠ n in atTop, 1 ≤ q n)
    (ratio : Tendsto (fun n => (b n:ℝ) / q n) atTop (𝓝 0))
    (small : Tendsto (fun n => siteNorm (A n).L / (siteNorm Y.tensor)^n) atTop (𝓝 0))
    (t : ∀ n, Fin (k n) → WireTerm (Y.localPower n))
    (rep : ∀ᶠ n in atTop, k n ≤ m n ∧ (∑ i, (t n i).output) = (A n).Z)
    (terms : Tendsto (fun n => B (m n) / (n:ℝ)) atTop (𝓝 0)) :
    ∃ loss : ℕ → ℝ, Tendsto (fun n => loss n/n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∃ i : Fin (k n),
        IsGreatest (Set.range (fun j => (t n j).cost P)) ((t n i).cost P) ∧
        n*Y.weight P - loss n ≤ (t n i).cost P := by
  exact product_maximum_from_bound F A (per_copy_product F A external hq ratio small).1
    hq small t rep terms
