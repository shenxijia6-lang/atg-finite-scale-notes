import ATG.Geometry
import ATG.LogBranches

namespace ATG
noncomputable section
def cost3 (a h : ℝ) (x y z : ℕ) :=
  side a h * B x + side (1-a) h * B y + B z

variable {K x y z : ℕ} {a h : ℝ} (ha : 0 < a) (hb : a < 1)

theorem cost_identity (a h : ℝ) (K x y z : ℕ) :
    cost3 a h x y z = (1+2*delta a h)*B K - 2*delta a h*B z +
      side a h * gap K x z + side (1-a) h * gap K y z := by
  unfold cost3 delta gap
  ring

theorem cut_identity (a h : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    cost3 a h x y z = (side a h-delta a h)*B (x*z) +
      (side (1-a) h-delta a h)*B (y*z) + delta a h*B (x*y) := by
  rw [B_mul hx hz,B_mul hy hz,B_mul hx hy]
  unfold cost3 delta
  ring

def Delta (a h : ℝ) := 1+delta a h

theorem rho_identity (a h : ℝ) (hk : 0 < K) (hz : 0 < z) :
    cost3 a h x y z = Delta a h*B K + delta a h*bits (1/rho K z) +
      side a h*gap K x z + side (1-a) h*gap K y z := by
  have e : bits (1/rho K z) = -bits (rho K z) := by
    unfold bits; rw [one_div,Real.log_inv,neg_div]
  rw [e,rho_log hk hz,cost_identity a h K]
  unfold Delta
  ring

include ha hb
theorem Cap.lower (c : Cap K x y z) (h : ℝ) :
    (1+delta a h)*B K ≤ cost3 a h x y z := by
  obtain ⟨l,r,s⟩ := c.cuts
  obtain ⟨p,q,t⟩ := coefficients ha hb h
  rw [cut_identity a h c.x0 c.y0 c.z0]
  have e : 1+delta a h = (side a h-delta a h)+(side (1-a) h-delta a h)+delta a h := by
    unfold delta
    ring
  rw [e,add_mul,add_mul]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (B_mono c.k l) (sub_nonneg.mpr q))
    (mul_le_mul_of_nonneg_left (B_mono c.k r) (sub_nonneg.mpr t))) (mul_le_mul_of_nonneg_left (B_mono c.k s) p)

theorem Cap.z_one (c : Cap K x y 1) (h : ℝ) :
    (1+2*delta a h)*B K ≤ cost3 a h x y 1 := by
  rw [cost_identity a h K,B_one,mul_zero,sub_zero]
  have l := (ha.trans_le (side_ge a h)).le
  have r := ((sub_pos.mpr hb).trans_le (side_ge (1-a) h)).le
  linarith [mul_nonneg l c.gaps.1,mul_nonneg r c.gaps.2.1]

theorem Cap.flat (c : Cap K x y z) (hd : delta a h = 0) :
    B K ≤ cost3 a h x y z := by simpa [hd] using c.lower ha hb h

omit ha hb in
theorem Cap.weighted_gap (c : Cap K x y z) (h : ℝ) :
    mu a * (gap K x z + gap K y z) ≤
      side a h * gap K x z + side (1-a) h * gap K y z := by
  have u : mu a ≤ side a h := (min_le_left ..).trans (side_ge a h)
  have v : mu a ≤ side (1-a) h := (min_le_right ..).trans (side_ge (1-a) h)
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right u c.gaps.1)
    (mul_le_mul_of_nonneg_right v c.gaps.2.1)

theorem Cap.branch_small (c : Cap K x y z) (hd : 0 < delta a h)
    (hz : 2 ≤ z) (hρ : rho K z ≤ 1) :
    delta a h * bits (1 / rho K z) + mu a * rho K z / 10 ≤
      cost3 a h x y z - Delta a h * B K ∧
    delta a h * bits (mu a / (20*delta a h)) ≤
      delta a h * bits (1 / rho K z) + mu a * rho K z / 10 := by
  have hp : 0 < mu a := lt_min ha (sub_pos.mpr hb)
  have hk := c.k
  have p : 0 < rho K z := by unfold rho; positivity
  have t : min (rho K z) 1 / 10 ≤ gap K x z + gap K y z := c.excess hz
  rw [min_eq_left hρ] at t
  constructor
  · rw [rho_identity a h c.k c.z0]
    linarith [mul_le_mul_of_nonneg_left t hp.le,c.weighted_gap (a := a) h]
  · let w := mu a / (20 * delta a h)
    have wp : 0 < w := by unfold w; positivity
    have ew : delta a h * w = mu a / 20 := by unfold w; field_simp
    have u : bits (w * rho K z) ≤ 2 * (w * rho K z) := by
      exact bits_le_twice (mul_pos wp p)
    rw [bits_mul wp p] at u
    have t' := mul_le_mul_of_nonneg_left u hd.le
    have e : bits (1 / rho K z) = -bits (rho K z) := by
      unfold bits; rw [one_div,Real.log_inv,neg_div]
    rw [e]
    change delta a h * bits w ≤ _
    linarith [congrArg (fun r : ℝ => r * rho K z) ew]

omit ha hb in
theorem Cap.branch_large (c : Cap K x y z) (hd : 0 < delta a h) (small : delta a h ≤ mu a/20)
    (hz : 2 ≤ z) (hρ : 1 ≤ rho K z) :
    let U := gap K x z + gap K y z
    (mu a-delta a h)*U ≤ cost3 a h x y z - Delta a h * B K ∧
    mu a / 20 ≤ (mu a-delta a h)*U ∧
    delta a h * bits (mu a / (20*delta a h)) ≤ mu a / 20 := by
  intro U
  have hp : 0 < mu a := by linarith
  have t : min (rho K z) 1 / 10 ≤ U := c.excess hz
  rw [min_eq_right hρ] at t
  refine ⟨?_,?_,?_⟩
  · rw [cost_identity a h K]
    unfold Delta U
    linarith [c.weighted_gap (a := a) h,mul_le_mul_of_nonneg_left c.gaps.2.2 hd.le]
  · nlinarith
  · have p : 1 ≤ mu a / (20*delta a h) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    apply (mul_le_mul_of_nonneg_left (bits_le_from_max p) hd.le).trans
    exact le_of_eq (by field_simp)

theorem Cap.finite (c : Cap K x y z) (hd : 0 < delta a h) (small : delta a h ≤ mu a/20) :
    (1+delta a h)*B K + delta a h * min (B K) (bits (mu a/(20*delta a h))) ≤
      cost3 a h x y z := by
  rcases eq_or_ne z 1 with e|e
  · subst z
    linarith [c.z_one ha hb h,
      mul_le_mul_of_nonneg_left (min_le_left (B K) (bits (mu a/(20*delta a h)))) hd.le]
  have zp := c.z0
  have hz : 2 ≤ z := by omega
  have g : delta a h * bits (mu a/(20*delta a h)) ≤ cost3 a h x y z - Delta a h * B K := by
    rcases le_total (rho K z) 1 with t|t
    · obtain ⟨u,v⟩ := c.branch_small ha hb hd hz t
      exact v.trans u
    · obtain ⟨u,v,w⟩ := c.branch_large hd small hz t
      exact w.trans (v.trans u)
  unfold Delta at g
  linarith [mul_le_mul_of_nonneg_left (min_le_right (B K) (bits (mu a/(20*delta a h)))) hd.le]

theorem Cap.tree (c : Cap K x y z) (h : ℝ)
    (small : delta a h ≤ mu a/(20*K)) :
    (1+2*delta a h)*B K ≤ cost3 a h x y z := by
  rcases (coefficients ha hb h).1.eq_or_lt with e|hd
  · simpa [← e] using c.lower ha hb h
  have k : (1:ℝ) ≤ K := by exact_mod_cast c.k
  have b := (le_div_iff₀ (by linarith : (0:ℝ) < 20*K)).mp small
  have le : delta a h ≤ mu a/20 := by nlinarith
  have t : B K ≤ bits (mu a/(20*delta a h)) := by
    apply bits_mono (by linarith)
    rw [le_div_iff₀ (by positivity)]
    linarith
  have f := c.finite ha hb hd le
  rw [min_eq_left t] at f
  linarith
