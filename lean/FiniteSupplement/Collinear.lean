import FiniteSupplement.Saturation

/-! Supplement, (2). This is the capacity proof of the same collinear
statement. It retains each intermediate bound and the test j=1. -/
namespace ATG.FiniteSupplement
open Real Finset
noncomputable section
variable {a : ℝ} {m K N s x y z : ℕ}

def pairBound (T : Term N) := min (T.x*T.z) (T.y*T.z)

def geometric (a : ℝ) (T : Term N) : ℝ :=
  ((T.x*T.z:ℕ):ℝ)^a * ((T.y*T.z:ℕ):ℝ)^(1-a)

theorem bits_exp {k : ℕ} (hk : 0 < k) : (2:ℝ)^B k = (k:ℝ) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), B,bits,mul_div_cancel₀ _ ln2pos.ne',
    Real.exp_log (by positivity)]

theorem geometric_cost (ha : 0 < a) (hb : a < 1) (T : Term N) :
    T.cost a 0 = a*B (T.x*T.z) + (1-a)*B (T.y*T.z) ∧
      (2:ℝ)^T.cost a 0 = geometric a T := by
  obtain ⟨hx,hy,hz⟩ := T.pos
  have e : T.cost a 0 = a*B (T.x*T.z) + (1-a)*B (T.y*T.z) := by
    rw [Term.cost,cost3,side_zero ha,side_zero (sub_pos.mpr hb),B_mul hx hz,B_mul hy hz]
    ring
  refine ⟨e,?_⟩
  rw [e, Real.rpow_add (by norm_num : (0:ℝ)<2), mul_comm a (B _),
    mul_comm (1-a) (B _), Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), bits_exp (Nat.mul_pos hx hz),
    bits_exp (Nat.mul_pos hy hz)]
  rfl

theorem geometric_bounds (ha : 0 < a) (hb : a < 1) (hk : 0 < K)
    (T : Term N) (cost : T.cost a 0 ≤ B K) :
    capacity T.x T.y T.z ≤ pairBound T ∧
    (pairBound T:ℝ) ≤ geometric a T ∧ geometric a T ≤ K := by
  obtain ⟨hx,hy,hz⟩ := T.pos
  have h₀ : 0 < pairBound T := lt_min (Nat.mul_pos hx hz) (Nat.mul_pos hy hz)
  obtain ⟨e,b⟩ := geometric_cost ha hb T
  refine ⟨capacity_pair ..,?_,?_⟩
  · rw [← b, ← bits_exp h₀]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [e]
    linarith [mul_le_mul_of_nonneg_left (B_mono h₀ (min_le_left ..)) ha.le,
      mul_le_mul_of_nonneg_left (B_mono h₀ (min_le_right ..)) (sub_nonneg.mpr hb.le)]
  · rw [← b,← bits_exp hk]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) cost

theorem collinear_chain (_hm : 0 < m) (hk : 0 < K) (hn : N = m*K)
    (ha : 0 < a) (hb : a < 1) (hs : s ≤ m) (T : Fin s → Term N)
    (eq : (∑ i, (T i).maps.output) = shared3 N)
    (cost : ∀ i, (T i).cost a 0 ≤ B K) :
    let g := fun i => capacity (T i).x (T i).y (T i).z
    N ≤ ∑ i, g i ∧ (∑ i, g i) ≤ ∑ i, pairBound (T i) ∧
    (↑(∑ i, pairBound (T i)) : ℝ) ≤ ∑ i, geometric a (T i) ∧
    (∑ i, geometric a (T i)) ≤ (s:ℝ)*K ∧ s*K ≤ m*K ∧ m*K = N := by
  have b (i) := geometric_bounds ha hb hk (T i) (cost i)
  refine ⟨exact_capacity T eq, sum_le_sum (fun i _ => (b i).1), ?_, ?_,
    Nat.mul_le_mul_right K hs, hn.symm⟩
  · rw [Nat.cast_sum]
    exact sum_le_sum (fun i _ => (b i).2.1)
  · simpa using sum_le_sum (s := (univ : Finset (Fin s))) (fun i _ => (b i).2.2)

/-- The trial at one uses the positive widths and the equality of the
two incident products. Work over ℕ without a truncated K−z term. -/
theorem trial_one (hx : 0 < x) (hz : 0 < z) (equal : x*z = y*z)
    (full : x*z = capacity x y z) : z = 1 := by
  have xy := Nat.eq_of_mul_eq_mul_right hz equal
  subst y
  have step := capacity_test (y := x) (j := 1) hx hz
  rw [← full] at step
  have e : (x-1)*(z-1) + 1*x + z = x*z + 1 := by
    cases x with
    | zero => omega
    | succ x =>
      cases z with
      | zero => omega
      | succ z => simp only [Nat.succ_sub_one]; ring
  omega

theorem collinear_capacity (hm : 0 < m) (hk : 0 < K) (hn : N = m*K)
    (ha : 0 < a) (hb : a < 1) (hs : s ≤ m) (T : Fin s → Term N)
    (eq : (∑ i, (T i).maps.output) = shared3 N)
    (cost : ∀ i, (T i).cost a 0 ≤ B K) :
    s = m ∧
    (∀ i, capacity (T i).x (T i).y (T i).z = K ∧ pairBound (T i) = K ∧
      geometric a (T i) = K ∧ (T i).x*(T i).z = K ∧ (T i).y*(T i).z = K ∧
      (T i).x = K ∧ (T i).y = K ∧ (T i).z = 1) ∧
    ∃! I, Realizes K T I := by
  have chain := collinear_chain hm hk hn ha hb hs T eq cost
  have b (i) := geometric_bounds ha hb hk (T i) (cost i)
  have bound (i) : pairBound (T i) ≤ K := by
    exact_mod_cast (b i).2.1.trans (b i).2.2
  obtain ⟨es,full⟩ := capacity_full hk hn hs T chain.1 (fun i => (b i).1.trans (bound i))
  have step (i : Fin s) : pairBound (T i) = K ∧ geometric a (T i) = K ∧
      (T i).x*(T i).z = K ∧ (T i).y*(T i).z = K ∧
      (T i).x = K ∧ (T i).y = K ∧ (T i).z = 1 := by
    have u := le_antisymm (bound i) ((full i).ge.trans (b i).1)
    have v : geometric a (T i) = K :=
      le_antisymm (b i).2.2 ((congrArg Nat.cast u).ge.trans (b i).2.1)
    obtain ⟨hx,hy,hz⟩ := (T i).pos
    have c := mul_le_mul_of_nonneg_right (cost i) ln2pos.le
    rw [Term.cost,cost_units,side_zero ha,side_zero (sub_pos.mpr hb),
      B,bits,div_mul_cancel₀ _ ln2pos.ne'] at c
    have le := le_min_iff.mp (show K ≤ min ((T i).x*(T i).z) ((T i).y*(T i).z) from u.ge)
    obtain ⟨p,q⟩ := ATGSupplement.weighted_saturation hk hx hy hz ha hb c le.1 le.2
    have z1 := trial_one hx hz (p.trans q.symm) (p.trans (full i).symm)
    exact ⟨u,v,p,q,by simpa [z1] using p,by simpa [z1] using q,z1⟩
  have count : N = s*K := by rwa [es]
  exact ⟨es,fun i => ⟨full i,step i⟩,
    partition_after_widths hk count T eq (fun i => (step i).2.2.2.2)⟩

end
end ATG.FiniteSupplement
