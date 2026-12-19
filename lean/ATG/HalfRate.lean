import ATG.TensorPaths

namespace ATG
open Filter Topology Real
noncomputable section

def halfDelta (n : ℕ) := ((2:ℝ)^n)^(-(1/2:ℝ))
def halfHeight (n : ℕ) := √(halfDelta n + (halfDelta n)^2)

theorem half_geometry {D : ℝ} (hD : 0 ≤ D) :
    delta (1/2) √(D+D^2) = D := by
  have s : side (1/2) √(D+D^2) = 1/2+D := by
    unfold side
    rw [Real.sq_sqrt (by positivity),show (1/2:ℝ)^2+(D+D^2) = (1/2+D)^2 by ring,
      Real.sqrt_sq (by positivity)]
  rw [delta,show (1:ℝ)-1/2 = 1/2 by norm_num,s]
  ring

theorem half_sequence (n : ℕ) :
    delta (1/2) (halfHeight n) = halfDelta n ∧
    halfDelta n = 1/√((2:ℝ)^n) := by
  refine ⟨half_geometry (by unfold halfDelta; positivity),?_⟩
  rw [halfDelta,Real.rpow_neg (by positivity),Real.sqrt_eq_rpow]
  simp only [one_div]

def halfRatio (q : ℕ) (n : ℕ) :=
  (F3 (1/2) true (2^n) 1 0 q 0 (halfHeight n) - B (2^n))/(halfDelta n * B (2^n))

theorem half_ratio_eq {q : ℕ} (hq : 1 ≤ q) :
    halfRatio q = fun n => J (1/2) 2 (tensorSequence (1/2) 2 q true) n (halfHeight n) := by
  funext n
  have ha : (0:ℝ) < 1/2 := by norm_num
  have hb : (1:ℝ)/2 < 1 := by norm_num
  have e : F3 (1/2) true (2^n) 1 0 q 0 0 = B (2^n) := by
    have h := F3_height ha hb (Nat.pow_pos (n := n) (show 0 < 2 by decide)) le_rfl
      hq (le_refl 0) zero_lt_one (Or.inl (rfl : 0 = (0:ℕ))) 0 true
    have p : 0 < mu (1/2) := lt_min ha (sub_pos.mpr hb)
    simp only [exact_size,single_block,delta_zero ha hb,mul_zero,add_zero,one_mul] at h
    exact h (.inl (by positivity))
  rw [J,tensorSequence,e,(half_sequence n).1]
  rfl

theorem half_rate_bounds {q : ℕ} (hq : 1 ≤ q) :
    Tendsto halfHeight atTop (𝓝[≠] 0) ∧
    3/2 ≤ liminf (halfRatio q) atTop ∧
      liminf (halfRatio q) atTop ≤ limsup (halfRatio q) atTop ∧
      limsup (halfRatio q) atTop ≤ 2 := by
  have u := F3_exponential (a := 1/2) (d := 2) (h := halfHeight)
    (rate := 1/2) (r := fun _ => 0) (by norm_num) (by norm_num) (by decide)
    hq (by norm_num) tendsto_const_nhds
    (Eventually.of_forall fun n => by rw [add_zero]; exact (half_sequence n).1) true
  rw [half_ratio_eq hq]
  have e : 1+min (1:ℝ) (1/2) = 3/2 := by norm_num
  exact ⟨u.1,e ▸ u.2.1⟩

theorem half_rate_if_exact {q : ℕ} {w : ℕ → ℝ} {X Y Z : ℕ → ℕ}
    (hq : 1 ≤ q) (hw : Tendsto w atTop (𝓝 0))
    (dims : ∀ᶠ n in atTop, 0 < X n ∧ 0 < Y n ∧ 0 < Z n ∧
      ∃ t : Maps3 (2^n) (X n) (Y n) (Z n), t.output = shared3 (2^n))
    (width : ∀ᶠ n in atTop, rho (2^n) (Z n) = ((2:ℝ)^n)^(-(1/2:ℝ)+w n))
    (extra : Tendsto (fun n => (gap (2^n) (X n) (Z n) + gap (2^n) (Y n) (Z n)) /
      (halfDelta n*B (2^n))) atTop (𝓝 0)) :
    Tendsto (halfRatio q) atTop (𝓝 (3/2)) := by
  rw [half_ratio_eq hq,show (3:ℝ)/2 = 1+1/2 by norm_num]
  apply F3_sufficient (r := fun _ => 0) (by norm_num) (by norm_num)
    (by decide) hq (by norm_num) (by norm_num) tendsto_const_nhds hw _ dims width
  · simp_rw [fun n => (half_sequence n).1]; exact extra
  · exact Eventually.of_forall fun n => by rw [add_zero]; exact (half_sequence n).1
