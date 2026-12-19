import ATG.Capacity

namespace ATG
noncomputable section

theorem B_inj {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (e : B a = B b) : a = b := by
  unfold B bits at e
  have t := (div_left_inj' ln2pos.ne').mp e
  exact_mod_cast Real.log_injOn_pos (by exact_mod_cast ha : (0:ℝ) < a)
    (by exact_mod_cast hb : (0:ℝ) < b) t

-- Adjacent widths a,b,c, then p = w13, q = w24, r = w14.
structure Four (R a b c p q r : ℕ) : Prop where
  b0 : 0 < b
  p0 : 0 < p
  q0 : 0 < q
  r0 : 0 < r
  cuts : R ≤ a*(p*r) ∧ R ≤ (b*p)*(q*r) ∧ R ≤ c*(q*r)
  left : Cap R a (b*q) (p*r)
  right : Cap R (b*p) c (q*r)

def cost4 (d e f i j k : ℝ) (a b c p q r : ℕ) :=
  d*B a + e*B b + f*B c + i*B p + j*B q + k*B r

def cutExcess (R D : ℕ) := B D - B R

variable {R a b c p q r : ℕ}

theorem cutExcess_log {D : ℕ} (hR : 0 < R) (hD : 0 < D) :
    cutExcess R D = bits ((D : ℝ) / R) := by
  rw [bits_div (by positivity) (by positivity)]
  rfl

theorem Four.nn (w : Four R a b c p q r) :
    0 ≤ cutExcess R (a*(p*r)) ∧ 0 ≤ cutExcess R (b*p*(q*r)) ∧
      0 ≤ cutExcess R (c*(q*r)) :=
  ⟨sub_nonneg.mpr (B_mono w.left.k w.cuts.1),
   sub_nonneg.mpr (B_mono w.left.k w.cuts.2.1),
   sub_nonneg.mpr (B_mono w.left.k w.cuts.2.2)⟩

theorem Four.local_gaps (w : Four R a b c p q r) :
    cutExcess R (a*(p*r)) = gap R a (p*r) ∧
    cutExcess R (b*p*(q*r)) = gap R (b*q) (p*r) ∧
    cutExcess R (b*p*(q*r)) = gap R (b*p) (q*r) ∧
    cutExcess R (c*(q*r)) = gap R c (q*r) := by
  unfold cutExcess gap
  rw [B_mul w.left.x0 w.left.z0,B_mul w.right.x0 w.right.z0,
    B_mul w.right.y0 w.right.z0,B_mul w.b0 w.p0,B_mul w.b0 w.q0,
    B_mul w.p0 w.r0,B_mul w.q0 w.r0]
  exact ⟨rfl,by ring,rfl,rfl⟩

theorem Four.local_bounds (w : Four R a b c p q r) :
    let u := cutExcess R (a*(p*r))
    let v := cutExcess R (b*p*(q*r))
    let t := cutExcess R (c*(q*r))
    (2 ≤ p*r → max (bits (rho R (p*r))) (min (rho R (p*r)) 1/10) ≤ u+v) ∧
    (2 ≤ q*r → max (bits (rho R (q*r))) (min (rho R (q*r)) 1/10) ≤ v+t) ∧
    B (p*r) ≤ 6*R*(u+v) ∧ B (q*r) ≤ 6*R*(v+t) := by
  obtain ⟨e₁,e₂,e₃,e₄⟩ := w.local_gaps
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · rw [e₁,e₂]; exact w.left.both_excess
  · rw [e₃,e₄]; exact w.right.both_excess
  · rw [e₁,e₂]; exact w.left.bridge
  · rw [e₃,e₄]; exact w.right.bridge

theorem Four.skip_bounds (w : Four R a b c p q r) :
    let u := cutExcess R (a*(p*r))
    let v := cutExcess R (b*p*(q*r))
    let t := cutExcess R (c*(q*r))
    B p+B q+B r ≤ B (p*r)+B (q*r) ∧
    B (p*r)+B (q*r) ≤ 6*R*(u+2*v+t) ∧
    6*R*(u+2*v+t) ≤ 12*R*(u+v+t) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [B_mul w.p0 w.r0,B_mul w.q0 w.r0]
    linarith [B_nn w.r0]
  · linarith [w.local_bounds.2.2.1,w.local_bounds.2.2.2]
  · have h := Nat.cast_nonneg (α := ℝ) R
    linarith [mul_nonneg h w.nn.1,mul_nonneg h w.nn.2.2]

theorem Four.cost_exact (w : Four R a b c p q r) (d e f i j k : ℝ) :
    cost4 d e f i j k a b c p q r = (d+e+f)*B R +
      (d*cutExcess R (a*(p*r)) + e*cutExcess R (b*p*(q*r)) + f*cutExcess R (c*(q*r))) -
      ((d+e-i)*B p + (e+f-j)*B q + (d+e+f-k)*B r) := by
  rw [w.local_gaps.1,w.local_gaps.2.2.1,w.local_gaps.2.2.2]
  unfold gap cost4
  rw [B_mul w.p0 w.r0,B_mul w.q0 w.r0,B_mul w.b0 w.p0]
  ring

theorem Four.cost_gap (w : Four R a b c p q r) {d e f i j k s M : ℝ}
    (ds : s ≤ d) (es : s ≤ e) (fs : s ≤ f)
    (hi : d+e-i ≤ M) (hj : e+f-j ≤ M) (hk : d+e+f-k ≤ M)
    (hm : 0 ≤ M) :
    (s-12*R*M)*(cutExcess R (a*(p*r)) + cutExcess R (b*p*(q*r)) +
      cutExcess R (c*(q*r))) ≤ cost4 d e f i j k a b c p q r - (d+e+f)*B R := by
  rw [w.cost_exact]
  obtain ⟨x,y,z⟩ := w.nn
  obtain ⟨h₁,h₂,h₃⟩ := w.skip_bounds
  have h := mul_le_mul_of_nonneg_left (h₁.trans (h₂.trans h₃)) hm
  linarith [mul_le_mul_of_nonneg_right ds x,mul_le_mul_of_nonneg_right es y,
    mul_le_mul_of_nonneg_right fs z,mul_le_mul_of_nonneg_right hi (B_nn w.p0),
    mul_le_mul_of_nonneg_right hj (B_nn w.q0),mul_le_mul_of_nonneg_right hk (B_nn w.r0)]

theorem fourExclusion {R a b c p q r : ℕ} (w : Four R a b c p q r)
    {d e f i j k s M : ℝ}
    (ds : s ≤ d) (es : s ≤ e) (fs : s ≤ f)
    (hi : d+e-i ≤ M) (hj : e+f-j ≤ M) (hk : d+e+f-k ≤ M)
    (hm : 0 ≤ M) (small : 12*R*M < s) :
    (d+e+f)*B R ≤ cost4 d e f i j k a b c p q r ∧
    (cost4 d e f i j k a b c p q r ≤ (d+e+f)*B R →
      a = R ∧ b = R ∧ c = R ∧ p = 1 ∧ q = 1 ∧ r = 1) := by
  let u := cutExcess R (a*(p*r))
  let v := cutExcess R (b*p*(q*r))
  let t := cutExcess R (c*(q*r))
  obtain ⟨xu,yv,zt⟩ := w.nn
  obtain ⟨h₁,h₂,h₃⟩ := w.skip_bounds
  have bound : B p+B q+B r ≤ 12*R*(u+v+t) := h₁.trans (h₂.trans h₃)
  have key : (s-12*R*M)*(u+v+t) ≤ cost4 d e f i j k a b c p q r - (d+e+f)*B R :=
    w.cost_gap ds es fs hi hj hk hm
  have hp := sub_pos.mpr small
  have nn : 0 ≤ u+v+t := add_nonneg (add_nonneg xu yv) zt
  refine ⟨sub_nonneg.mp ((mul_nonneg hp.le nn).trans key), fun he => ?_⟩
  have zero : u+v+t = 0 := by
    by_contra hn
    have pos := mul_pos hp (lt_of_le_of_ne nn (Ne.symm hn))
    linarith
  rw [zero, mul_zero] at bound
  have pp := B_nn w.p0
  have qq := B_nn w.q0
  have rr := B_nn w.r0
  have lp : B p = 0 := by linarith
  have lq : B q = 0 := by linarith
  have lr : B r = 0 := by linarith
  unfold u v t at zero
  simp only [w.local_gaps.1,w.local_gaps.2.2.1,w.local_gaps.2.2.2,gap,
    B_mul w.p0 w.r0,B_mul w.q0 w.r0,B_mul w.b0 w.p0] at zero xu yv zt
  exact ⟨B_inj w.left.x0 w.left.k (by linarith), B_inj w.b0 w.left.k (by linarith),
    B_inj w.right.y0 w.left.k (by linarith), B_inj w.p0 Nat.one_pos (lp.trans B_one.symm),
    B_inj w.q0 Nat.one_pos (lq.trans B_one.symm), B_inj w.r0 Nat.one_pos (lr.trans B_one.symm)⟩
