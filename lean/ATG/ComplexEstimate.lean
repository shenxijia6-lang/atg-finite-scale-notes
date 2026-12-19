import ATG.PerCopy

/-! The grid-free last clause of the same Theorem 8.1, separately
parameterized. Neither that clause nor 8.3 is used for the integer bounds. -/
namespace ATG
open Real Finset
noncomputable section

variable {a h ε : ℝ} {N m k b q : ℕ}

def Comparison81Complex (P : PlaneSpectrum a h) (N : ℕ) : Prop :=
  ∀ Z L : Cube N → ℂ, Z ≠ 0 →
    (∀ i, (diagonal3 N i : ℂ) = Z i + L i) →
    let x := alpha (relError L)
    let w := Delta a h * B N
    0 < theta x 0 → theta x 0 * (w-spectrum P.points Z) ≤
      x * max 0 (spectrum P.points L - w) + Delta a h * entropy x 0

def complexPrices (a h : ℝ) (N m : ℕ) (ε : ℝ) : Set ℝ :=
  {C | ∃ k, k ≤ m ∧ ∃ t : Fin k → Term N,
    frob (coeff3 N) (shared3 N - ∑ i, (t i).maps.output) ≤ ε * √N ∧
    IsGreatest (Set.range (fun i => (t i).cost a h)) C}

theorem grid_free_superset (a h : ℝ) (N m b q : ℕ) (ε : ℝ) :
    actualPrices a true N m b q ε h ⊆ complexPrices a h N m ε := by
  rintro C ⟨k,hk,t,⟨G,L,d,_,_,hg,hl⟩,top⟩
  refine ⟨k,hk,t,?_,top⟩
  rw [hg rfl,add_zero] at d
  rw [show frob (coeff3 N) (shared3 N) = √N from tensor_norm3 N] at hl
  have diff : shared3 N - (∑ i, (t i).maps.output) = L := by
    apply coeff3_inj; rw [d,map_sub,map_add,add_sub_cancel_left]
  rwa [diff]

theorem complex_bound81 (ha : 0 < a) (hb : a < 1) (hn : 1 ≤ N)
    (hs : ε < 1) (ht : 0 < theta (alpha ε) 0)
    (P : PlaneSpectrum a h) (external : Comparison81Complex P N)
    {C : ℝ} (hc : C ∈ complexPrices a h N m ε) :
    Delta a h*(B N-B m) - loss a h N (alpha ε) 0 ≤ C := by
  obtain ⟨k,hkm,t,budget,top⟩ := hc
  obtain ⟨j,_⟩ := top.1
  have hk : 1 ≤ k := Nat.zero_lt_of_lt j.isLt
  let Z := coeff3 N (∑ i, (t i).maps.output)
  let L := coeff3 N (shared3 N - ∑ i, (t i).maps.output)
  have p (i : Cube N) : (diagonal3 N i : ℂ) = Z i + L i := by
    rw [← shared3_coeff]
    unfold L Z
    rw [map_sub,Pi.sub_apply]; ring
  have upper : spectrum P.points Z ≤ C + Delta a h*B m :=
    sum_spectrum_price P t hk hkm (fun i => top.2 ⟨i,rfl⟩)
  have nz := output_nonzero (G := 0) (Z := Z) (L := L) hn (le_refl 1) hs
    (fun i => by simpa using p i) (fun _ => dvd_zero _) budget
  have n0 : 0 < N := hn
  have el : 0 ≤ relError L := by unfold relError; positivity
  have eu : relError L ≤ ε := (div_le_iff₀ (by positivity : 0 < √(N:ℝ))).mpr budget
  have u := alpha_nonneg el
  have v := alpha_mono el eu
  have ht' : 0 < theta (alpha (relError L)) 0 := by unfold theta at *; linarith
  have lo := external Z L nz p ht'
  have l : Delta a h * B N - spectrum P.points Z ≤ loss a h N (alpha (relError L)) 0 := by
    unfold loss
    rw [add_zero,le_div_iff₀' ht']
    exact lo.trans (add_le_add (mul_le_mul_of_nonneg_left (excess_bound P.inhabited hn L) u) le_rfl)
  have r := l.trans (loss_ratio_mono u (le_refl 0) v ht
    (mul_nonneg (coefficients ha hb h).1 (B_nn hn)) (delta_positive a h).le)
  unfold loss
  linarith

theorem complex_bound83 (hn : 1 ≤ N) (he : 0 ≤ ε) (hs : ε < 1)
    (P : PlaneSpectrum a h) (external : Comparison83 P N)
    {C : ℝ} (hc : C ∈ complexPrices a h N m ε) :
    Delta a h*bits ((1-ε^2)*N/m) ≤ C := by
  obtain ⟨k,hkm,t,budget,top⟩ := hc
  obtain ⟨j,_⟩ := top.1
  have hk : 1 ≤ k := Nat.zero_lt_of_lt j.isLt
  have p : 0 < 1-ε^2 := by nlinarith
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  have mp := kp.trans_le (Nat.cast_le.mpr hkm)
  have n0 : 0 < N := hn
  apply le_trans _ (correlation_lower hn hk he hs P external
    (fun i => (t i).maps.rows) (fun i => (t i).pos) (fun i => top.2 ⟨i,rfl⟩) ?_)
  · exact mul_le_mul_of_nonneg_left (bits_mono (by positivity)
      (div_le_div_of_nonneg_left (by positivity) kp (by exact_mod_cast hkm))) (delta_positive a h).le
  · have e : diagVec N - WithLp.toLp 2 (fun p => ∑ i, (t i).maps.rows.array p) =
        (WithLp.toLp 2 (coeff3 N (shared3 N - ∑ i, (t i).maps.output)) :
          EuclideanSpace ℂ (Cube N)) := by
      ext p
      change (diagonal3 N p : ℂ) - ∑ i, (t i).maps.rows.array p = _
      rw [WithLp.ofLp_toLp,map_sub,Pi.sub_apply,shared3_coeff,map_sum,Finset.sum_apply]
      simp only [Maps3.coeff]
    rw [e,EuclideanSpace.norm_eq]
    exact budget

theorem F3_zero_grid_relaxation (ha : 0 < a) (hb : a < 1) (hn : 1 ≤ N) (hm : 1 ≤ m)
    (he : 0 ≤ ε) (hs : ε < 1) (ht : 0 < theta (alpha ε) 0)
    (P : PlaneSpectrum a h) (external : Comparison81Complex P N) :
    Delta a h*(B N-B m) - loss a h N (alpha ε) 0 ≤ F3 a true N m b q ε h :=
  complex_bound81 ha hb hn hs ht P external
    (grid_free_superset a h N m b q ε (F3_min ha hb hn hm he hs h).1)
