import ATG.Effective
import ATG.Results

/-! The two iterated limits for varying integral budgets. Existence of
each inner limit on the required tail precedes the use of limUnder. -/
namespace ATG
open Real Filter Topology
noncomputable section

variable {a : ℝ} {d : ℕ} {m q : ℕ → ℕ} {ε : ℕ → ℝ}

def effectiveJ (a : ℝ) (noG : Bool) (N m q : ℕ) (ε h : ℝ) :=
  (F3 a noG N m 0 q ε h - F3 a noG N m 0 q ε 0)/(delta a h*B (effective N m ε))

theorem F3_effective_limits (ha : 0 < a) (hb : a < 1) (hd : 2 ≤ d) (noG : Bool)
    (hm : ∀ᶠ n in atTop, 1 ≤ m n) (hq : ∀ᶠ n in atTop, 1 ≤ q n)
    (he : ∀ᶠ n in atTop, 0 ≤ ε n) (ts : Tendsto ε atTop (𝓝 0))
    (tm : Tendsto (fun n : ℕ => B (m n)/(n:ℝ)) atTop (𝓝 0)) :
    let K := fun n => effective (d^n) (m n) (ε n)
    let f := fun n => effectiveJ a noG (d^n) (m n) (q n) (ε n)
    Tendsto (fun n => B (K n)/B (d^n)) atTop (𝓝 1) ∧
    Tendsto (fun n => B (K n)) atTop atTop ∧
    (∀ᶠ n in atTop, 1 < K n ∧ F3 a noG (d^n) (m n) 0 (q n) (ε n) 0 = B (K n) ∧
      (∀ᶠ h in 𝓝[≠] (0:ℝ), f n h = 2) ∧ Tendsto (f n) (𝓝[≠] 0) (𝓝 2)) ∧
    (∀ h : ℝ, h ≠ 0 → Tendsto (fun n => f n h) atTop (𝓝 1)) ∧
    Tendsto (fun h => limUnder atTop (fun n => f n h)) (𝓝[≠] (0:ℝ)) (𝓝 1) ∧
    Tendsto (fun n => limUnder (𝓝[≠] (0:ℝ)) (f n)) atTop (𝓝 2) := by
  intro K f
  have dp : 0 < d := by omega
  have ratio := effective_ratio_eventual hd hm he ts tm
  have grow : Tendsto (fun n => B (K n)) atTop atTop := by
    apply (ratio.pos_mul_atTop zero_lt_one (bits_grow hd)).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ (B_pos (Nat.one_lt_pow hn.ne' (show 1 < d from hd))).ne'
  have valid : ∀ᶠ n in atTop, 1 ≤ m n ∧ 1 ≤ q n ∧ 0 ≤ ε n ∧ ε n < 1 ∧
      0 < B (K n) ∧ f n = response a noG (d^n) (m n) (q n) (ε n) := by
    filter_upwards [hm,hq,he,ts.eventually (gt_mem_nhds zero_lt_one),
      grow.eventually (eventually_gt_atTop 0)] with n hmn hqn hen hsn hkn
    refine ⟨hmn,hqn,hen,hsn,hkn,?_⟩
    funext h
    unfold f effectiveJ response
    rw [F3_eq ha hb (Nat.pow_pos dp) hmn hen hsn,F3_eq ha hb (Nat.pow_pos dp) hmn hen hsn]
  have flat : ∀ᶠ n in atTop, 1 < K n ∧
      F3 a noG (d^n) (m n) 0 (q n) (ε n) 0 = B (K n) ∧
      (∀ᶠ h in 𝓝[≠] (0:ℝ), f n h = 2) ∧ Tendsto (f n) (𝓝[≠] 0) (𝓝 2) := by
    filter_upwards [valid] with n v
    obtain ⟨hmn,hqn,hen,hsn,hkn,eq⟩ := v
    have dn := Nat.pow_pos (n := n) dp
    have kp : 0 < K n := (effective_size dn hmn hen hsn).1
    have e := effective_flat ha hb dn hmn hqn hen hsn noG hkn
    rw [eq,F3_eq ha hb dn hmn hen hsn]
    refine ⟨?_,effective_zero ha hb dn hmn hqn hen hsn noG,e,
      tendsto_const_nhds.congr' (e.mono fun _ t => t.symm)⟩
    by_contra! h
    have h₀ : K n = 1 := by omega
    rw [h₀,B_one] at hkn
    exact lt_irrefl _ hkn
  have scale (h : ℝ) (hh : h ≠ 0) : Tendsto (fun n => f n h) atTop (𝓝 1) := by
    have p := delta_pos ha hb hh
    have e := ((tendsto_const_nhds (x := 18*(1+delta a h))).div_atTop
      ((tendsto_sqrt_atTop.comp grow).const_mul_atTop p)).const_add 1
    rw [add_zero] at e
    apply tendsto_const_nhds.squeeze' e
    · filter_upwards [valid] with n v
      obtain ⟨hmn,hqn,hen,hsn,hkn,eq⟩ := v
      rw [eq]
      exact (effective_estimate ha hb (Nat.pow_pos dp) hmn hqn hen hsn noG hkn hh).1
    · filter_upwards [valid] with n v
      obtain ⟨hmn,hqn,hen,hsn,hkn,eq⟩ := v
      rw [eq]
      exact (effective_estimate ha hb (Nat.pow_pos dp) hmn hqn hen hsn noG hkn hh).2
  refine ⟨ratio,grow,flat,scale,?_,?_⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact (scale h hh).limUnder_eq.symm
  · apply tendsto_const_nhds.congr'
    filter_upwards [flat] with n hn
    exact hn.2.2.2.limUnder_eq.symm
