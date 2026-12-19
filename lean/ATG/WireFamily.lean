import ATG.SiteSpectrum

/-! Maximum, before taking the supremum, for a collection of possibly
different wire inputs and sitewise maps. -/
namespace ATG
open Real Finset
open scoped Classical
noncomputable section

variable {S : Type}

structure WireTerm (I : S → Type) where
  input : LabelFamily S
  wires : input.wires
  maps : ∀ s, Vec (input.localAt s) →ₗ[ℂ] Vec (I s)

variable [Fintype S] {I : S → Type} {P : S ↪ Plane}

def WireTerm.output (t : WireTerm I) := atSites t.maps t.input.tensor
def WireTerm.cost (P : S ↪ Plane) (t : WireTerm I) := t.input.weight P

variable [∀ s, Fintype (I s)] {m k : ℕ}

omit [Fintype S] [∀ s, Fintype (I s)] in
theorem WireTerm.length_sum (P : S ↪ Plane) (t : WireTerm I) :
    ∃ a b : Fin t.input.count → S, (∀ i, a i ≠ b i ∧
      (t.input.readers i : Set S) = {a i,b i}) ∧
      t.cost P = ∑ i, length (P (a i)) (P (b i)) * B (t.input.d i) := by
  choose a b h e using fun i => Finset.card_eq_two.mp (t.wires i)
  have pair (i) : (t.input.readers i : Set S) = {a i,b i} := by simp [e i]
  exact ⟨a,b,fun i => ⟨h i,pair i⟩,sum_congr (s₁ := univ) rfl fun i _ => t.input.wire_price P i (pair i)⟩

theorem SitePoint.restriction (φ : SitePoint P) (t : WireTerm I) :
    φ.value t.output ≤ (2:ℝ)^(t.cost P / placedSemi P) := by
  rw [WireTerm.cost,← φ.product_value]
  exact φ.mono _ _

theorem SitePoint.terms (φ : SitePoint P) (hp : 0 < placedSemi P)
    (t : Fin k → WireTerm I) (hk : 1 ≤ k) (hkm : k ≤ m) {C : ℝ}
    (h : ∀ i, (t i).cost P ≤ C) :
    φ.value (∑ i, (t i).output) ≤ (2:ℝ)^((C+placedSemi P*B m)/placedSemi P) := by
  apply (φ.sum_bound _ univ).trans
  have hm : 0 < m := hk.trans hkm
  calc
    _ ≤ ∑ _i : Fin k, (2:ℝ)^(C/placedSemi P) := by
      apply sum_le_sum
      intro i _
      exact (φ.restriction _).trans (rpow_le_rpow_of_exponent_le (by norm_num)
        (div_le_div_of_nonneg_right (h i) hp.le))
    _ ≤ _ := by
      rw [sum_const,card_fin,nsmul_eq_mul,add_div,mul_div_cancel_left₀ _ hp.ne',
        rpow_add (by norm_num : (0:ℝ)<2)]
      have e : (2:ℝ)^B m = m := by
        rw [B,bits,rpow_def_of_pos (by norm_num : (0:ℝ)<2),
          mul_div_cancel₀ _ ln2pos.ne',exp_log (by positivity)]
      rw [e,mul_comm _ (m:ℝ)]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkm) (by positivity)

theorem product_sum_price [Nonempty S] (F : SiteSpectrum P)
    (t : Fin k → WireTerm I) (hk : 1 ≤ k) (hkm : k ≤ m) {C : ℝ}
    (h : ∀ i, (t i).cost P ≤ C) :
    sitePrice F (∑ i, (t i).output) ≤ C + placedSemi P * B m := by
  let i : Fin k := ⟨0,hk⟩
  have pos := add_nonneg (((t i).input.weight_nonneg P).trans (h i))
    (mul_nonneg (placedSemi_nonneg P) (B_nn (hk.trans hkm)))
  unfold sitePrice
  split
  next hp =>
    apply csSup_le ((F.nonempty hp).image _)
    rintro _ ⟨φ,_,rfl⟩
    by_cases hz : (∑ j, (t j).output) = 0
    · simpa [hz,φ.zero,bits] using pos
    apply (mul_le_mul_of_nonneg_left
      (bits_mono (φ.pos _ hz) (φ.terms hp t hk hkm h)) hp.le).trans_eq
    rw [bits,log_rpow (by norm_num)]
    field_simp [ln2pos.ne']
  next => exact pos
