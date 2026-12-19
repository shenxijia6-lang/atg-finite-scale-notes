import ATG.ExactModels
import ATG.Criterion

/-! Candidate 2: the computations and the conditional implication only. -/
namespace ATG
open Filter Topology Real
noncomputable section

theorem endpoint_left (u : ℝ) {h : ℝ} (hh : 0 < h) :
    side (u*h) h / h = √(1+u^2) := by
  apply (div_eq_iff hh.ne').mpr
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity : 0 ≤ √(1+u^2)*h)).mp
  rw [Real.sq_sqrt (by positivity),mul_pow (√(1+u^2)) h,Real.sq_sqrt (by positivity)]
  ring

theorem endpoint_right (u : ℝ) :
    Tendsto (fun h : ℝ => (1 - side (1-u*h) h)/h) (𝓝[>] 0) (𝓝 u) := by
  have c : Continuous (fun h : ℝ => (2*u-(1+u^2)*h)/(1 + side (1-u*h) h)) := by
    have nn (h : ℝ) : 1 + side (1-u*h) h ≠ 0 :=
      ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _))
    unfold side at *
    fun_prop (disch := exact nn _)
  have p := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [mul_zero,sub_zero,side_zero zero_lt_one,show (1:ℝ)+1 = 2 by norm_num,
    mul_div_cancel_left₀ u (show (2:ℝ) ≠ 0 by norm_num)] at p
  refine p.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  change 0 < h at hh
  have pos : 0 < 1 + side (1-u*h) h :=
    add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)
  rw [div_eq_div_iff pos.ne' hh.ne']
  nlinarith [side_sq (1-u*h) h]

theorem endpoint_limit (u : ℝ) :
    Tendsto (fun h : ℝ => delta (u*h) h / h) (𝓝[>] 0) (𝓝 ((√(1+u^2)-u)/2)) := by
  refine ((tendsto_const_nhds.sub (endpoint_right u)).div_const 2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [← endpoint_left u (show 0 < h from hh)]
  unfold delta
  ring

theorem endpoint_invalid {N : ℕ} (hn : 1 ≤ N) {u : ℝ} (hu : 0 < u) (hs : u ≤ 1/2) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < u*h ∧ u*h < 1 ∧ mu (u*h)/(20*N) < delta (u*h) h := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hp : 0 < (N:ℝ) := by linarith
  have p : u/(20*N) < (√(1+u^2)-u)/2 := by
    have h₀ : 1 ≤ √(1+u^2) := Real.le_sqrt_of_sq_le (by nlinarith)
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have lim : Tendsto (fun h : ℝ => u*h) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := u)).mul
      (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Set.Ioi 0)))
  filter_upwards [self_mem_nhdsWithin,lim.eventually (gt_mem_nhds zero_lt_one),
    (endpoint_limit u).eventually (lt_mem_nhds p)] with h hh h₁ h₂
  change 0 < h at hh
  refine ⟨mul_pos hu hh,h₁,?_⟩
  calc
    _ ≤ u*h/(20*N) := div_le_div_of_nonneg_right (min_le_left ..) (by positivity)
    _ = u/(20*N)*h := by ring
    _ < _ := (lt_div_iff₀ hh).mp h₂

theorem capacity_322 : capacity 3 2 2 = 4 := by
  apply le_antisymm
  · exact capacity_test (y := 2) (show 2 ≤ 3 by decide) (le_refl 2)
  · obtain ⟨j,_,hj,e⟩ := capacity_attained 3 2 2
    rw [e]
    interval_cases j <;> decide

theorem cost_322 (a h : ℝ) :
    cost3 a h 3 2 2 - 2*(side a h + side (1-a) h) =
      1 - side (1-a) h - side a h * bits (4/3) := by
  have e : bits (4/3) = 2 - B 3 := by
    rw [bits_div (by norm_num) (by norm_num)]
    have h₄ : B 4 = 2 := by
      rw [show 4 = 2*2 from rfl,B_mul (by decide) (by decide),B_two]; norm_num
    simpa [B] using congrArg (fun x => x-B 3) h₄
  rw [cost3,B_two,e]
  ring

theorem endpoint_coefficient (u : ℝ) :
    Tendsto (fun h : ℝ =>
      (cost3 (u*h) h 3 2 2 - 2*(side (u*h) h + side (1-u*h) h))/h)
      (𝓝[>] 0) (𝓝 (u-√(1+u^2)*bits (4/3))) := by
  refine ((endpoint_right u).sub tendsto_const_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [cost_322,← endpoint_left u (show 0 < h from hh)]
  ring

theorem coefficient_negative : (1:ℝ)/10 - √(1+(1/10)^2)*bits (4/3) < 0 := by
  have l := Real.log_lt_log (show (0:ℝ) < 2 by norm_num)
    (show (2:ℝ) < (4/3:ℝ)^(10:ℕ) by norm_num)
  rw [Real.log_pow] at l
  have p : 1/10 < bits (4/3) := by
    rw [bits,lt_div_iff₀ ln2pos]
    norm_num at l
    linarith
  have s : 1 ≤ √(1+(1/10:ℝ)^2) := Real.le_sqrt_of_sq_le (by norm_num)
  nlinarith

theorem endpoint_competitor :
    ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < (1/10)*h ∧ (1/10)*h < 1 ∧
      cost3 ((1/10)*h) h 3 2 2 < 2*(side ((1/10)*h) h + side (1-(1/10)*h) h) := by
  filter_upwards [self_mem_nhdsWithin,endpoint_invalid (N := 4) (by decide)
    (show (0:ℝ) < 1/10 by norm_num) (by norm_num),
    (endpoint_coefficient (1/10)).eventually (gt_mem_nhds coefficient_negative)]
    with h hh h₀ t
  exact ⟨h₀.1,h₀.2.1,sub_neg.mp (by simpa using ((div_lt_iff₀ (show 0 < h from hh)).mp t))⟩

theorem endpoint_if_exact (q : ℕ) (ex : ∃ t : Maps3 4 3 2 2, t.output = shared3 4) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), F3 ((1/10)*h) true 4 1 0 q 0 h <
      2*(side ((1/10)*h) h + side (1-(1/10)*h) h) := by
  obtain ⟨t,et⟩ := ex
  filter_upwards [endpoint_competitor] with h H
  rw [F3_eq H.1 H.2.1 (by decide) (by decide) (le_refl _) zero_lt_one]
  exact lt_of_le_of_lt (exact_price H.1 H.2.1 (by decide) (by decide)
    (by decide) (by decide) (t.exact_iff.mp et)) H.2.2

theorem nontrivial_pair {y z : ℕ} (hy : 2 ≤ y) (hz : 2 ≤ z) : 4 ≤ y*z :=
  Nat.mul_le_mul hy hz
