import ATG.Three

namespace ATG
noncomputable section
open Filter Topology Real

-- A reduction certificate at one height. The lower witness can be one
-- selected summand. The upper inequality is the independent tree construction.
structure Sandwich (a h : ℝ) (K : ℕ) (F : ℝ) : Prop where
  witness : ∃ x y z : ℕ, Cap K x y z ∧ cost3 a h x y z ≤ F
  tree : F ≤ (1+2*delta a h)*B K

theorem Sandwich.exactTree {a h F : ℝ} {K : ℕ} (s : Sandwich a h K F)
    (ha : 0 < a) (hb : a < 1) (small : delta a h ≤ mu a/(20*K)) :
    F = (1+2*delta a h)*B K := by
  obtain ⟨x,y,z,c,l⟩ := s.witness
  exact le_antisymm s.tree ((c.tree ha hb h small).trans l)

-- m=1, b=ε=0, N=d^n. The reduction and extraction bounds must
-- be supplied separately for each permitted q or exact model.
structure Bounds (a : ℝ) (d : ℕ) (F : ℕ → ℝ → ℝ) : Prop where
  ha : 0 < a
  hb : a < 1
  hd : 1 < d
  cert : ∀ n : ℕ, 0 < n → ∀ h : ℝ, Sandwich a h (d^n) (F n h)
  extract : ∀ n : ℕ, 0 < n → ∀ h : ℝ,
    F n h ≤ (1+delta a h)*(B (d^n)+18*√(B (d^n)))

def J (a : ℝ) (d : ℕ) (F : ℕ → ℝ → ℝ) (n : ℕ) (h : ℝ) :=
  (F n h - F n 0)/(delta a h*B (d^n))

variable {a : ℝ} {d n : ℕ} {F : ℕ → ℝ → ℝ}

theorem Bounds.base (b : Bounds a d F) (hn : 0 < n) : F n 0 = B (d^n) := by
  have hm : 0 < mu a := lt_min b.ha (sub_pos.mpr b.hb)
  rw [(b.cert n hn 0).exactTree b.ha b.hb (by rw [delta_zero b.ha b.hb]; positivity),
    delta_zero b.ha b.hb]
  ring

theorem Bounds.flat (b : Bounds a d F) (hn : 0 < n) :
    ∀ᶠ h in 𝓝[≠] (0:ℝ), J a d F n h = 2 := by
  have d0 := lt_trans Nat.zero_lt_one b.hd
  have hm : 0 < mu a := lt_min b.ha (sub_pos.mpr b.hb)
  have t : ContinuousAt (delta a) 0 := by unfold delta side; fun_prop
  have e : ∀ᶠ h in 𝓝 (0:ℝ), delta a h < mu a/(20*↑(d^n : ℕ)) :=
    t.eventually_lt continuousAt_const (by rw [delta_zero b.ha b.hb]; positivity)
  filter_upwards [e.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with h small hh
  change h ≠ 0 at hh
  have p := delta_pos b.ha b.hb hh
  have q := B_pos (Nat.one_lt_pow hn.ne' b.hd)
  unfold J
  rw [b.base hn, (b.cert n hn h).exactTree b.ha b.hb small.le]
  apply (div_eq_iff (by positivity : delta a h * B (d^n) ≠ 0)).mpr
  ring

theorem Bounds.scale (b : Bounds a d F) {h : ℝ} (hh : h ≠ 0) :
    Tendsto (fun n => J a d F n h) atTop (𝓝 1) := by
  have p := delta_pos b.ha b.hb hh
  have t : Tendsto (fun n : ℕ => B (d^n)) atTop atTop := by
    apply (tendsto_natCast_atTop_atTop.atTop_mul_const (B_pos b.hd)).congr'
    filter_upwards with n
    unfold B bits
    rw [Nat.cast_pow, log_pow, mul_div_assoc]
  have u := (tendsto_const_nhds (x := 18*(1+delta a h))).div_atTop
    ((tendsto_sqrt_atTop.comp t).const_mul_atTop p)
  have v := (tendsto_const_nhds (x := (1:ℝ))).add u
  rw [add_zero] at v
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds v
  · filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨x,y,z,c,l⟩ := (b.cert n hn h).witness
    have q := B_pos (Nat.one_lt_pow hn.ne' b.hd)
    unfold J
    rw [b.base hn]
    apply (le_div_iff₀ (by positivity : 0 < delta a h*B (d^n))).mpr
    linarith [c.lower b.ha b.hb h]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    change J a d F n h ≤ 1 + 18*(1+delta a h)/(delta a h*√(B (d^n)))
    have q := B_pos (Nat.one_lt_pow hn.ne' b.hd)
    unfold J
    rw [b.base hn]
    apply (div_le_iff₀ (by positivity : 0 < delta a h*B (d^n))).mpr
    rw [add_mul, one_mul]
    have eq : 18*(1+delta a h)/(delta a h*√(B (d^n)))*(delta a h*B (d^n)) =
        18*(1+delta a h)*√(B (d^n)) := by
      field_simp
      rw [sq_sqrt q.le]
    rw [eq]
    linarith [b.extract n hn h]

theorem Bounds.iterated (b : Bounds a d F) :
    Tendsto (fun h => limUnder atTop (fun n => J a d F n h)) (𝓝[≠] (0:ℝ)) (𝓝 1) ∧
    Tendsto (fun n => limUnder (𝓝[≠] (0:ℝ)) (J a d F n)) atTop (𝓝 2) := by
  constructor
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact (b.scale (show h ≠ 0 from hh)).limUnder_eq.symm
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have t : Tendsto (J a d F n) (𝓝[≠] 0) (𝓝 2) :=
      tendsto_const_nhds.congr' ((b.flat hn).mono fun _ e => e.symm)
    exact t.limUnder_eq.symm
