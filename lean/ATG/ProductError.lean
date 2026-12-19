import ATG.SiteSpectrum

/-! The grid is imposed on the total Z. No size bound on G and no
congruence condition on L are part of this record. -/
namespace ATG
open Real Finset
open scoped Classical
noncomputable section

variable {S : Type} [Fintype S]

structure ProductError (Y : LabelFamily S) (n b q : ℕ) where
  Z : SiteTensor (Y.localPower n)
  G : SiteTensor (Y.localPower n)
  L : SiteTensor (Y.localPower n)
  sum : Y.power n = Z + G + L
  grid : ∀ w, ∃ u : ℤ, siteCoeff _ Z w = (u:ℂ)/2^b
  large : ∀ w, ∃ g : ℤ, siteCoeff _ G w = (2:ℂ)^q*g

variable {Y : LabelFamily S} {n b q : ℕ} (A : ProductError Y n b q)

def ProductError.rel := siteNorm A.L / siteNorm (Y.power n)

theorem ProductError.rel_eq : A.rel = siteNorm A.L / (siteNorm Y.tensor)^n := by
  rw [rel,Y.power_norm]

theorem ProductError.coord (w : Cells (Y.localPower n)) :
    siteCoeff _ (Y.power n) w = siteCoeff _ A.Z w + siteCoeff _ A.G w + siteCoeff _ A.L w := by
  rw [A.sum,map_add,map_add,Pi.add_apply,Pi.add_apply]

theorem ProductError.grid_L (w : Cells (Y.localPower n)) :
    ∃ l : ℤ, siteCoeff _ A.L w = (l:ℂ)/2^b := by
  obtain ⟨u,hu⟩ := A.grid w
  obtain ⟨g,hg⟩ := A.large w
  have y : ∃ m : ℤ, siteCoeff _ (Y.power n) w = (m:ℂ) := by
    rw [LabelFamily.power,supported_coeff]
    split
    · exact ⟨1,by simp⟩
    · exact ⟨0,by simp⟩
  obtain ⟨m,hm⟩ := y
  have eq := A.coord w
  rw [hm,hu,hg] at eq
  refine ⟨2^b*(m-2^q*g)-u,?_⟩
  push_cast
  have h : (2:ℂ)^b ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp at eq ⊢
  linear_combination -eq

theorem ProductError.nonzero (hq : 1 ≤ q) (hs : A.rel < 1) : A.Z ≠ 0 := by
  intro e
  rw [rel,div_lt_iff₀ (Y.power_norm_pos n),one_mul] at hs
  have all (w : Cells (Y.localPower n)) :
      ‖siteCoeff _ (Y.power n) w‖^2 ≤ ‖siteCoeff _ A.L w‖^2 := by
    have eq := A.coord w
    rw [e,map_zero,Pi.zero_apply,zero_add] at eq
    rw [LabelFamily.power,supported_coeff] at eq ⊢
    split
    next hw =>
      rw [if_pos hw] at eq
      obtain ⟨g,hg⟩ := A.large w
      rw [hg] at eq
      have h : 2 ∣ (2:ℤ)^q*g := dvd_mul_of_dvd_left
        (by simpa using pow_dvd_pow (2:ℤ) hq) _
      have ne : 1-(2:ℤ)^q*g ≠ 0 := by omega
      have l : siteCoeff _ A.L w = ((1-(2:ℤ)^q*g : ℤ):ℂ) := by
        push_cast
        rw [eq_sub_iff_add_eq,add_comm]
        exact eq.symm
      rw [l,norm_one,Complex.norm_intCast,← Int.cast_abs]
      have t : (1:ℝ) ≤ ↑|1-(2:ℤ)^q*g| := by exact_mod_cast Int.one_le_abs ne
      nlinarith
    next => simp
  exact (not_lt.mpr (sqrt_le_sqrt (sum_le_sum (s := univ) fun w _ => all w))) hs

theorem ProductError.rel_nonneg : 0 ≤ A.rel := by
  unfold rel siteNorm
  positivity

theorem ProductError.rel_small (ht : 0 < theta (alpha A.rel) (beta b q)) : A.rel < 1 := by
  by_contra! e
  have h := alpha_mono zero_le_one e
  have w : alpha 1 = 2 := by
    rw [alpha,show (1:ℝ)+3*1 = 2*2 by norm_num,bits_mul (by norm_num) (by norm_num)]
    have t : bits 2 = 1 := by rw [bits,div_self ln2pos.ne']
    rw [t]; norm_num
  unfold theta at ht
  linarith [beta_nonneg b q]
