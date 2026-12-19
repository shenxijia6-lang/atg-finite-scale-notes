import ATG.Identities
import ATG.Minor

/-! The final sufficient condition of §5. Existence of such a sequence of
exact restrictions is a hypothesis throughout. -/
namespace ATG
open Real Filter Topology
noncomputable section
variable {K x y z : ℕ}

theorem exact_cap (hk : 0 < K) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    {t : Tri (Fin K) x y z} (et : ExactBlock t) : Cap K x y z := by
  have total : ∀ i j k, (diag3 i j k : ℂ) = t.value i j k := by
    intro i j k
    rw [et]
    simp [diag3]
  have r : 0 < Fintype.card (Fin K) := by simpa using hk
  simpa using capacity_single t (T := diag3) (fun _ _ _ => Int.ModEq.refl _) total r hx hy hz

theorem exact_price {a h : ℝ} {q : ℕ} (ha : 0 < a) (hb : a < 1)
    (hk : 0 < K) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    {t : Tri (Fin K) x y z} (et : ExactBlock t) :
    triMin a true K 1 0 q 0 h ≤ cost3 a h x y z := by
  apply (tri_attained ha hb hk Nat.one_pos (le_refl 0) zero_lt_one h).2
  refine ⟨fun _ => x, fun _ => y, fun _ => z,fun _ => t,
    fun _ => ⟨hx,hy,hz⟩,truncated_three (le_refl 0) zero_lt_one hk ?_,fun _ => le_rfl⟩
  intro i j k
  simp [et i j k,i.isLt]

theorem equal_width (hk : 0 < K) (hz : 0 < z)
    {t : Tri (Fin K) z z z} (et : ExactBlock t) : 1 ≤ rho K z := by
  have h : K ≤ z*z := by
    apply t.left_cut
    intro i j
    refine ⟨if i = j then 1 else 0,?_,Int.ModEq.refl _⟩
    rw [et]
    simp
  have u : 0 ≤ bits (rho K z) := by
    rw [rho_log hk hz,two_mul]
    exact gap_nn hk hz hz h
  exact (Real.log_nonneg_iff (by unfold rho; positivity : 0 < rho K z)).mp
    ((le_div_iff₀ ln2pos).mp u |>.trans' (by simp))

theorem sufficient_condition {a rate : ℝ} {d q : ℕ} {h r w : ℕ → ℝ}
    {X Y Z : ℕ → ℕ} (ha : 0 < a) (hb : a < 1) (hd : 2 ≤ d) (hq : 1 ≤ q)
    (hp : 0 < rate) (hl : rate < 1)
    (hr : Tendsto r atTop (𝓝 0)) (hw : Tendsto w atTop (𝓝 0))
    (e : ∀ᶠ n in atTop, delta a (h n) = ((d:ℝ)^n)^(-rate+r n))
    (dims : ∀ᶠ n in atTop, 0 < X n ∧ 0 < Y n ∧ 0 < Z n ∧
      ∃ t : Tri (Fin (d^n)) (X n) (Y n) (Z n), ExactBlock t)
    (width : ∀ᶠ n in atTop, rho (d^n) (Z n) = ((d:ℝ)^n)^(-rate+w n))
    (extra : Tendsto (fun n => (gap (d^n) (X n) (Z n) + gap (d^n) (Y n) (Z n)) /
      (delta a (h n)*B (d^n))) atTop (𝓝 0)) :
    Tendsto (fun n => J a d (repeated a d q true) n (h n)) atTop (𝓝 (1+rate)) := by
  let f := fun n => J a d (repeated a d q true) n (h n)
  let g := fun n => 1+(rate-w n)+3*((gap (d^n) (X n) (Z n)+gap (d^n) (Y n) (Z n))/
      (delta a (h n)*B (d^n)))
  have lim : Tendsto g atTop (𝓝 (1+rate)) := by
    simpa only [sub_zero,mul_zero,add_zero] using!
      (((hw.const_sub rate).const_add 1).add (extra.const_mul 3))
  have dp : 0 < d := by omega
  have t := repeated_bounds ha hb hd hq true
  have sm := (exponential_small hd hp hr e).eventually (gt_mem_nhds zero_lt_one)
  have ev : ∀ᶠ n in atTop, 1 ≤ f n ∧ f n ≤ g n := by
    filter_upwards [eventually_gt_atTop 0,e,dims,width,sm] with n hn h₁ h₂ h₃ h₄
    have kn : 0 < d^n := Nat.pow_pos dp
    have de : 0 < delta a (h n) := by rw [h₁]; positivity
    have ne : h n ≠ 0 := by
      intro z; rw [z,delta_zero ha hb] at de; exact lt_irrefl _ de
    have bn := B_pos (Nat.one_lt_pow hn.ne' t.hd)
    refine ⟨(t.estimates hn ne).1,?_⟩
    obtain ⟨px,py,pz,T,ht⟩ := h₂
    obtain ⟨l,r',_⟩ := (exact_cap kn px py pz ht).gaps
    have bound : side a (h n) ≤ 3 ∧ side (1-a) (h n) ≤ 3 := by
      unfold delta at h₄
      constructor <;> linarith [side_ge a (h n),side_ge (1-a) (h n)]
    have eq : bits (1 / rho (d^n) (Z n)) = (rate - w n)*B (d^n) := by
      unfold B bits
      rw [h₃,one_div,log_inv,log_rpow (by positivity),Nat.cast_pow]
      ring
    have price := exact_price (q := q) (h := h n) ha hb kn px py pz ht
    rw [rho_identity a (h n) kn pz,eq,Delta] at price
    unfold f J g
    rw [t.base hn, div_le_iff₀ (mul_pos de bn), add_mul,mul_assoc 3,
      div_mul_cancel₀ _ (mul_pos de bn).ne']
    unfold repeated
    linarith [mul_le_mul_of_nonneg_right bound.1 l,mul_le_mul_of_nonneg_right bound.2 r']
  have lo := (exponential_bounds ha hb hd hq hp hr e true).1
  rw [min_eq_right hl.le] at lo
  have low := isBoundedUnder_of_eventually_ge (ev.mono fun _ z => z.1)
  have up : f ≤ᶠ[atTop] g := ev.mono fun _ z => z.2
  exact tendsto_of_le_liminf_of_limsup_le lo
    ((limsup_le_limsup up low.isCoboundedUnder_le lim.isBoundedUnder_le).trans lim.limsup_eq.le)
    (lim.isBoundedUnder_le.mono_le up) low
