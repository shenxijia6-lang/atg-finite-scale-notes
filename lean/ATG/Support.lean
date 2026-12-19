import ATG.Geometry
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! The support-function normalization W from §1.2 of the source.
The product type stores coordinates only. Length is Euclidean. -/
namespace ATG
open Real Set intervalIntegral
noncomputable section

abbrev Plane := ℝ × ℝ
def proj (θ : ℝ) (x : Plane) := x.1*cos θ + x.2*sin θ
def support (S : Set Plane) (θ : ℝ) := sSup (proj θ '' S)
def meanSupport (f : ℝ → ℝ) := (∫ θ in (0:ℝ)..2*π, f θ)/2
def semi (S : Set Plane) := meanSupport (support S)

theorem support_hull {S : Set Plane} (h : S.Finite) (ne : S.Nonempty) :
    support (convexHull ℝ S) = support S := by
  funext θ
  have lin : IsLinearMap ℝ (proj θ) := by
    constructor
    · intro a b; simp [proj]; ring
    · intro c a; simp [proj]; ring
  have bound : convexHull ℝ S ⊆ {x | proj θ x ≤ support S θ} := by
    apply convexHull_min _ (convex_halfSpace_le lin _)
    intro x hx
    exact le_csSup (h.image (proj θ)).bddAbove (mem_image_of_mem _ hx)
  have non := ne.mono (subset_convexHull ℝ S)
  have up : support S θ ∈ upperBounds (proj θ '' convexHull ℝ S) := by
    rintro _ ⟨x,hx,rfl⟩; exact bound hx
  exact le_antisymm (csSup_le (non.image _) up)
    (csSup_le (ne.image _) fun _ ht => le_csSup ⟨_,up⟩ (image_mono (subset_convexHull ℝ S) ht))

theorem phase {x : ℝ} (hx : 0 < x) (y : ℝ) :
    ∃ α : ℝ, ∀ θ : ℝ, proj θ (x,y) = side x y * sin (θ + α) := by
  let r := side x y
  have rp : 0 < r := hx.trans_le (side_ge x y)
  have sq : r^2 = x^2+y^2 := side_sq x y
  have a : -1 ≤ y/r := (le_div_iff₀ rp).mpr (by nlinarith)
  have b : y/r ≤ 1 := (div_le_iff₀ rp).mpr (by nlinarith)
  have t : 1-(y/r)^2 = (x/r)^2 := by
    field_simp
    linarith
  refine ⟨arccos (y/r), fun θ => ?_⟩
  change x*cos θ + y*sin θ = r*sin _
  rw [sin_add,cos_arccos a b,sin_arccos,t,sqrt_sq (by positivity)]
  field_simp
  ring

theorem integral_line {x : ℝ} (hx : 0 < x) (y : ℝ) :
    (∫ θ in (0:ℝ)..π, |proj θ (x,y)|) = 2*side x y := by
  obtain ⟨α,h⟩ := phase hx y
  have per : Function.Periodic (fun θ => |sin θ|) π := by intro θ; simp [sin_add_pi]
  have pos := hx.trans_le (side_ge x y)
  have base : (∫ θ in (0:ℝ)..π, |sin θ|) = 2 := by
    calc
      _ = ∫ θ in (0:ℝ)..π, sin θ := by
        apply integral_congr
        rw [uIcc_of_le pi_pos.le]
        exact fun θ hθ => abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
      _ = _ := by rw [integral_sin]; simp; norm_num
  have rot : (∫ θ in (0:ℝ)..π, |sin (θ+α)|) = 2 := by
    rw [integral_comp_add_right (fun t => |sin t|),zero_add,add_comm π,
      per.intervalIntegral_add_eq α 0,zero_add]
    exact base
  simp_rw [h,abs_mul,abs_of_pos pos]
  rw [integral_const_mul,rot,mul_comm]

theorem mean_pair {f : ℝ → ℝ} (hf : Continuous f) :
    meanSupport f = (∫ θ in (0:ℝ)..π, f θ + f (θ+π))/2 := by
  unfold meanSupport
  have g : Continuous (fun θ => f (θ+π)) := by fun_prop
  rw [integral_add (hf.intervalIntegrable _ _) (g.intervalIntegrable _ _),
    integral_comp_add_right f, zero_add,two_mul,
    integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]

theorem mean_add_sub {f g h : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    meanSupport (fun t => f t + g t - h t) =
      meanSupport f + meanSupport g - meanSupport h := by
  unfold meanSupport
  rw [integral_sub ((show Continuous (fun t => f t + g t) by fun_prop).intervalIntegrable _ _) (hh.intervalIntegrable _ _),
    integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  ring
