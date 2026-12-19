import ATG.ErrorBoundary
import ATG.PriceDomains
import ATG.SiteSpectrum

/-! Conventions at zero, and two limitations of the implications.
None of the examples has an unresolved rigidity assertion as premise. -/
namespace ATG
open Real Filter Topology Finset
open scoped Classical
noncomputable section

variable {N b q : ℕ} {a h ε v : ℝ}

def signedRetain (N b : ℕ) (ε : ℝ) : ℤ := ⌈(1-(2:ℝ)^(2*b)*ε^2)*N⌉

theorem retain_signed (N b : ℕ) (ε : ℝ) :
    (retain N b ε : ℤ) = max 0 (signedRetain N b ε) ∧
    (1 ≤ retain N b ε ↔ 1 ≤ signedRetain N b ε) ∧
    (1 ≤ signedRetain N b ε → (retain N b ε:ℤ) = signedRetain N b ε) := by
  unfold signedRetain retain
  rw [← Int.ceil_toNat]
  omega

theorem retain_below_domain :
    signedRetain 2 1 (3/4) = -2 ∧ retain 2 1 (3/4) = 0 := by
  have e : signedRetain 2 1 (3/4) = -2 := by
    unfold signedRetain
    rw [Int.ceil_eq_iff]
    norm_num
  exact ⟨e,by have := (retain_signed 2 1 (3/4)).1; omega⟩

theorem signed_block {m : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ signedRetain N b ε) :
    (block (retain N b ε) m : ℤ) = ⌈(signedRetain N b ε : ℝ)/m⌉ := by
  have h : (retain N b ε:ℝ) = signedRetain N b ε := by
    exact_mod_cast (retain_signed N b ε).2.2 hr
  have p := (retain_signed N b ε).2.1.mpr hr
  rw [block,← h,← Int.ceil_toNat,Int.toNat_of_nonneg (Int.ceil_nonneg (by positivity))]

def extendedSpectrum (P : PlaneSpectrum a h) (Z : Cube N → ℂ) : EReal :=
  if Z = 0 then ⊥ else (spectrum P.points Z : EReal)

theorem spectrum_at_zero (P : PlaneSpectrum a h) (N : ℕ) :
    extendedSpectrum P (0 : Cube N → ℂ) = ⊥ ∧
    spectrum P.points (0 : Cube N → ℂ) = 0 := by
  exact ⟨if_pos rfl,spectrum_zero P.inhabited⟩

theorem actual_spectrum (P : PlaneSpectrum a h) {Z : Cube N → ℂ} (ne : Z ≠ 0) :
    extendedSpectrum P Z = (spectrum P.points Z : EReal) :=
  if_neg ne

theorem crossing_one (hn : 1 ≤ N) (hq : 1 ≤ q) (he : 0 ≤ ε) (hs : ε < 1)
    (hr : retain N 0 ε = 1) (hv : 0 < v) (vs : v ≤ 1/6) (noG : Bool) :
    (∀ u : ℝ, |u| ≤ v/2 → F4 (moving v u) noG N q ε = 0) ∧
    HasDerivAt (fun u => F4 (moving v u) noG N q ε) 0 0 := by
  have h (u : ℝ) (hu : |u| ≤ v/2) : F4 (moving v u) noG N q ε = 0 := by
    rw [F4_path hn hq he hs hv (by simpa [hr] using vs) noG hu,hr,B_one,mul_zero]
  refine ⟨h,?_⟩
  have e : (fun u => F4 (moving v u) noG N q ε) =ᶠ[𝓝 0] (fun _ => (0:ℝ)) := by
    have t : ContinuousAt (fun u : ℝ => |u|) 0 := by fun_prop
    filter_upwards [t.eventually_lt (continuousAt_const (y := v/2)) (by simpa using half_pos hv)]
      with u hu
    exact h u hu.le
  exact e.hasDerivAt_iff.mpr (hasDerivAt_const _ _)

theorem merge_overlap :
    ∃ t : Maps3 1 1 1 1, let X := t.output
    mapAll (merge 1) (blockSum X X) = shared3 1 ∧
    coeff3 1 X (0,0,0) = 1/2 ∧
    ¬ Disjoint (errorSupport (coeff3 1 X)) (errorSupport (coeff3 1 X)) := by
  let t := (weightedTree (fun _ : Fin 1 => 1/2)).maps
  have x : coeff3 1 t.output (0,0,0) = 1/2 := by
    simp [t,weighted_coeff,diagonal3,diag3]
  refine ⟨t,?_,x,?_⟩
  · rw [merge_blocks]
    apply coeff3_inj
    funext p
    rw [map_add,Pi.add_apply,shared3_coeff]
    unfold t
    rw [weighted_coeff]
    ring
  · intro d
    have m : (0,0,0) ∈ errorSupport (coeff3 1 t.output) :=
      mem_filter.mpr ⟨mem_univ _,by rw [x]; norm_num⟩
    exact disjoint_left.mp d m m
