import ATG.OutputRank
import ATG.Convergence

/-! The three Hilbert series bounds of §4. The spaces of degree ≤ n
are cumulative. Taking successive differences cancels the common
geometric factor, as verified by series_expansion. -/
namespace ATG
open Filter Topology Finset Submodule
noncomputable section
variable {I P D K : Type} [Fintype I] [Fintype P] [Fintype D]
  [CommRing K] [Algebra ℂ K] {u v : I → K} {r : P → K}
  {x : D → K} {T : I → I → I → ℤ} {s : ℝ}

def prevDim (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => f n

def hilbertSeries (L W : Submodule ℂ K) (s : ℝ) :=
  ∑' n, (hilbert L W n - prevDim (hilbert L W) n)*s^n

theorem series_expansion {L W : Submodule ℂ K}
    (h : Summable (fun n => hilbert L W n*s^n)) :
    HasSum (fun n => (hilbert L W n - prevDim (hilbert L W) n)*s^n)
      ((1-s) * ∑' n, hilbert L W n*s^n) := by
  have prev : HasSum (fun n => prevDim (hilbert L W) n * s^n)
      (s * ∑' n, hilbert L W n*s^n) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [prevDim,range_one,sum_singleton,zero_mul,sub_zero]
    exact (h.hasSum.mul_left s).congr_fun (fun i => by rw [pow_succ]; ring)
  rw [sub_mul,one_mul]
  exact (h.hasSum.sub prev).congr_fun fun i => sub_mul ..

theorem series_limit (u v : I → K) (r : P → K) {W : Submodule ℂ K}
    (hw : W ≤ linSpace u v r) (hs : 0 < s) (hs' : s < 1) :
    Tendsto (fun n => (1-s)*discount s n (hilbert (linSpace u v r) W))
      atTop (𝓝 (hilbertSeries (linSpace u v r) W s)) := by
  have t := hilbert_summable u v r hw hs hs'
  rw [hilbertSeries,(series_expansion t).tsum_eq]
  exact t.tendsto_sum_tsum_nat.const_mul _

omit [Fintype I] [Fintype P] in
theorem rel_le (u v : I → K) (r : P → K) : relSpace r ≤ linSpace u v r := by
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact lin_r u v r i

theorem free_series (hx : AlgebraicIndependent ℂ x) (lin : ∀ i, x i ∈ linSpace u v r)
    (hs : 0 < s) (hs' : s < 1) :
    ((1-s)⁻¹)^Fintype.card D ≤ hilbertSeries (linSpace u v r) ⊥ s := by
  classical
  have z := (tendsto_pow_atTop_nhds_zero_of_lt_one hs.le hs').comp (tendsto_add_atTop_nat 1)
  have g := ((hasSum_geometric_of_lt_one hs.le hs').tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)).pow (Fintype.card D)
  have lim := (z.const_sub 1).mul g
  rw [sub_zero,one_mul] at lim
  apply le_of_tendsto' lim
  intro n
  let m := Fintype.card D*n+(n+1)
  have fin := finite_lin u v r
  have first := free_lower (D := D) hs.le hs' n
  have sub := discount_mono (n := m) hs.le (fun k _ =>
    free_count_le hx (lin_one u v r) lin fin n k)
  have sum := hilbert_summable u v r bot_le hs hs'
  rw [hilbertSeries,(series_expansion sum).tsum_eq]
  apply first.trans
  exact mul_le_mul_of_nonneg_left (sub.trans (sum.sum_le_tsum _
    (fun i _ => mul_nonneg (hilbert_nonneg bot_le fin i) (by positivity)))) (sub_pos.mpr hs').le

theorem section_series (u v : I → K) (r : P → K) (hs : 0 < s) (hs' : s < 1) :
    (1-s)^Fintype.card P * hilbertSeries (linSpace u v r) ⊥ s ≤
      hilbertSeries (linSpace u v r) (relSpace r) s := by
  apply le_of_tendsto_of_tendsto' ((series_limit u v r bot_le hs hs').const_mul _)
    (series_limit u v r (rel_le u v r) hs hs')
  intro n
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (linear_sections r (lin_r u v r) (finite_lin u v r) hs.le hs'.le n) (sub_pos.mpr hs').le

theorem output_series_lower (eqn : ∀ i, equation T u v i ∈ relSpace r * linSpace u v r)
    (hx : AlgebraicIndependent ℂ x) (lin : ∀ i, x i ∈ linSpace u v r)
    (hs : 0 < s) (hs' : s < 1) :
    (1-s)^Fintype.card P * ((1-s)⁻¹)^Fintype.card D ≤ hilbertSeries (outLinear T) ⊥ s := by
  have sp := sub_pos.mpr hs'
  apply (mul_le_mul_of_nonneg_left (free_series hx lin hs hs') (pow_nonneg sp.le _)).trans
  apply (section_series u v r hs hs').trans
  apply le_of_tendsto_of_tendsto' (series_limit u v r (rel_le u v r) hs hs')
    (series_limit _ _ _ bot_le hs hs')
  intro n
  exact mul_le_mul_of_nonneg_left (discount_mono hs.le
    (fun k _ => output_comparison eqn k)) sp.le

theorem output_series_upper [DecidableEq I] (ht : ModDiag T) (hs : 0 < s) (hs' : s < 1) :
    hilbertSeries (outLinear T) ⊥ s ≤ ((1+s)/(1-s))^Fintype.card I := by
  apply le_of_tendsto' (series_limit _ _ _ bot_le hs hs')
  intro n
  have last := discount_mono (n := n) hs.le (fun _ h =>
    output_bound ht (Nat.le_of_lt h))
  exact (mul_le_mul_of_nonneg_left last (sub_pos.mpr hs').le).trans (good_upper hs.le hs' n)
