import ATG.ProductLower
import ATG.PriceChecks
import ATG.ProductProjection

/-! G = 0. Apply the general product inequalities directly to the
unconstrained complex approximation, before restricting the grid. -/
namespace ATG
open Real Finset
open scoped Classical
noncomputable section

variable {S : Type} [Fintype S] {P : S ↪ Plane} (F : SiteSpectrum P)
    (Y : LabelFamily S) (n : ℕ) (Z : SiteTensor (Y.localPower n))

def productRelative := siteNorm (Y.power n - Z) / siteNorm (Y.power n)

theorem productRelative_eq (i : ∀ s, Fintype (Y.localPower n s)) :
    productRelative Y n Z = @siteNorm S _ _ i (Y.power n - Z) / @siteNorm S _ _ i (Y.power n) :=
  congrArg₂ (· / ·) (siteNorm_instances _ _ _) (siteNorm_instances _ _ _)

theorem productRelative_nn : 0 ≤ productRelative Y n Z := by
  unfold productRelative siteNorm
  positivity

theorem product_relaxed_bound
    (ext : Comparison81ProductComplex F Y n) (ht : 0 < theta (alpha (productRelative Y n Z)) 0)
    (o : Plane) :
    let x := alpha (productRelative Y n Z)
    theta x 0 * (Y.powerWeight P n - productReading F Y n Z) ≤
      x * Y.starCost P n o + placedSemi P * entropy x 0 :=
  product_complex_lower F Y n (Z := Z) (L := Y.power n-Z) ext (by abel) ht o

theorem product_relaxed_cosine [Nonempty S] (ext : Comparison83Product F Y n)
    (hs : productRelative Y n Z < 1) :
    Y.powerWeight P n + placedSemi P * bits (1-(productRelative Y n Z)^2) ≤
      productReading F Y n Z :=
  product_cosine_lower F Y n (Z := Z) (L := Y.power n-Z) ext (by abel) hs

variable {d m : ℕ} {a h ε : ℝ}
    (ha : 0 < a) (hb : a < 1) (hd : 1 ≤ d)
    (T : SiteSpectrum (trianglePlacement ha hb h))

theorem relaxed_output {k : ℕ} (t : Fin k → Term (d^n))
    (e : frob (coeff3 (d^n)) (shared3 (d^n) - ∑ i, (t i).maps.output) ≤ ε * √(d^n:ℕ)) :
    productRelative (triangleLabel hd) n (wordOutput hd n t) ≤ ε := by
  exact (productRelative_eq _ _ _ _).le.trans (wordOutput_budget hd n t e)

theorem relaxed_price {k : ℕ} (t : Fin k → Term (d^n)) (hk : k ≤ m) {C : ℝ}
    (top : IsGreatest (Set.range (fun i => (t i).cost a h)) C) :
    productReading T (triangleLabel hd) n (wordOutput hd n t) ≤ C + Delta a h * B m :=
  (productReading_eq T _ _ _ _).le.trans (wordOutput_price hd n t ha hb T hk top)

theorem product_min81 (hm : 1 ≤ m) (he : 0 ≤ ε) (hs : ε < 1)
    (ht : 0 < theta (alpha ε) 0) (ext : Comparison81ProductComplex T (triangleLabel hd) n) :
    Delta a h*(B (d^n)-B m) - loss a h (d^n) (alpha ε) 0 ≤ complexMin a h (d^n) m ε ∧
    ∀ b q, Delta a h*(B (d^n)-B m) - loss a h (d^n) (alpha ε) 0 ≤
      F3 a true (d^n) m b q ε h := by
  have hn : 1 ≤ d^n := Nat.one_le_pow _ _ hd
  obtain ⟨min,bound⟩ := grid_free_min ha hb hn hm he hs h
  suffices v : Delta a h*(B (d^n)-B m) - loss a h (d^n) (alpha ε) 0 ≤ complexMin a h (d^n) m ε from
    ⟨v,fun b q => v.trans (bound b q)⟩
  obtain ⟨k,hk,t,e,top⟩ := min.1
  let Y := triangleLabel hd
  let W : SiteTensor (Y.localPower n) := wordOutput hd n t
  have p := productRelative_nn Y n W
  have v := alpha_mono p (relaxed_output n hd t e)
  have pos : 0 < theta (alpha (productRelative Y n W)) 0 := by unfold theta at *; linarith
  have u := product_relaxed_bound T Y n W ext pos (a,h)
  dsimp only [Y] at u
  rw [triangle_center_power,triangle_target_power,triangle_semi_placed] at u
  apply cost_from_comparison ha hb hn (alpha_nonneg p) le_rfl v ht _ (relaxed_price n ha hb hd T t hk top)
  rw [add_zero]
  exact u

theorem product_min83 (hm : 1 ≤ m) (he : 0 ≤ ε) (hs : ε < 1)
    (ext : Comparison83Product T (triangleLabel hd) n) :
    Delta a h*bits ((1-ε^2)*(d^n:ℕ)/m) ≤ complexMin a h (d^n) m ε ∧
    ∀ b q, Delta a h*bits ((1-ε^2)*(d^n:ℕ)/m) ≤ F3 a true (d^n) m b q ε h := by
  have hn : 1 ≤ d^n := Nat.one_le_pow _ _ hd
  obtain ⟨min,bound⟩ := grid_free_min ha hb hn hm he hs h
  suffices v : Delta a h*bits ((1-ε^2)*(d^n:ℕ)/m) ≤ complexMin a h (d^n) m ε from
    ⟨v,fun b q => v.trans (bound b q)⟩
  obtain ⟨k,hk,t,e,top⟩ := min.1
  have v := relaxed_output n hd t e
  have u := product_relaxed_cosine T (triangleLabel hd) n _ ext (v.trans_lt hs)
  rw [triangle_target_power,triangle_semi_placed] at u
  have p := productRelative_nn (triangleLabel hd) n (wordOutput hd n t)
  have j : 0 < 1-ε^2 := by nlinarith
  have x := (mul_le_mul_of_nonneg_left (bits_mono j
    (sub_le_sub_left (pow_le_pow_left₀ p v 2) 1)) (delta_positive a h).le)
  have c := u.trans (relaxed_price n ha hb hd T t hk top)
  have dp : 0 < (↑(d^n:ℕ) : ℝ) := Nat.cast_pos.mpr hn
  have mp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  rw [bits_div (mul_pos j dp) mp,bits_mul j dp]
  unfold B at c
  linarith

