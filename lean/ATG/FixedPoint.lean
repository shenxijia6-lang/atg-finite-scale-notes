import ATG.SharpScale
import ATG.PriceDomains
import Mathlib.Topology.Instances.EReal.Lemmas

/-! Fixed placement, fixed target. The number of summands enters only
after the per-copy lower estimate for the pointwise supremum. -/
namespace ATG
open Filter Topology Real Finset
noncomputable section

variable {a h : ℝ} {N m k b q d : ℕ}

def triangleDiam (a h : ℝ) := Metric.diam (point '' triple 1 a h)

theorem triangle_diameter (a h : ℝ) :
    1 ≤ triangleDiam a h ∧ side a h ≤ triangleDiam a h ∧
    side (1-a) h ≤ triangleDiam a h ∧ delta a h ≤ triangleDiam a h := by
  have bd := (show (triple 1 a h).Finite by simp [triple,base]).image point
  have A : point (0,0) ∈ point '' triple 1 a h := Set.mem_image_of_mem _ (by simp [triple,base])
  have B' : point (1,0) ∈ point '' triple 1 a h := Set.mem_image_of_mem _ (by simp [triple,base])
  have C : point (a,h) ∈ point '' triple 1 a h := Set.mem_image_of_mem _ (by simp [triple])
  have s := Metric.dist_le_diam_of_mem bd.isBounded A B'
  have l := Metric.dist_le_diam_of_mem bd.isBounded A C
  have r := Metric.dist_le_diam_of_mem bd.isBounded B' C
  have e : side (a-1) h = side (1-a) h := by
    rw [show a-1 = -(1-a) by ring]; simp only [side,neg_sq]
  simp only [← length_dist,length,sub_zero,e,side_zero zero_lt_one] at s l r
  exact ⟨s,l,r,by unfold delta triangleDiam; linarith⟩

theorem disappear_linear (ha : 0 < a) (hb : a < 1) (N : ℕ) (x y : ℝ) :
    Tendsto (fun h => (x+y)*(delta a h*B N)/theta x y) (𝓝 0) (𝓝 0) := by
  simpa using (((delta_at_zero ha hb).mul_const (B N)).const_mul (x+y)).div_const (theta x y)

theorem coord_bits (N : ℕ) : B (Fintype.card (Cube N)) = 3*B N := by
  rw [(coordinate_counts N).1,B_pow]; norm_num

theorem sum_spectrum_price (P : PlaneSpectrum a h) (t : Fin k → Term N)
    (hk : 1 ≤ k) (hkm : k ≤ m) {C : ℝ} (price : ∀ i, (t i).cost a h ≤ C) :
    spectrum P.points (coeff3 N (∑ i, (t i).maps.output)) ≤ C + Delta a h*B m := by
  have p := sum_price P.inhabited hk (fun i => (t i).maps.rows) (fun i => (t i).pos) price
  have e : coeff3 N (∑ i, (t i).maps.output) = fun p => ∑ i, (t i).maps.rows.array p :=
    funext (Maps3.sum_coeff (fun i => (t i).maps))
  rw [e]
  exact p.trans (by gcongr; exact (delta_positive a h).le; exact B_mono hk hkm)

theorem comparison11_triangle (P : PlaneSpectrum a h) (external : Comparison81 P N)
    (hn : 1 ≤ N) (hq : 1 ≤ q) {Z L : Cube N → ℂ} {U G : Cube N → ℤ}
    (hu : ∀ i, Z i = (U i:ℂ)/2^b)
    (sum : ∀ i, (diagonal3 N i : ℂ) = Z i + (G i:ℂ) + L i)
    (div : ∀ i, 2^q ∣ G i) :
    let x := alpha (relError L)
    let y := beta b q
    0 < theta x y →
      theta x y * (Delta a h*B N - spectrum P.points Z) ≤
        (x+y) * triangleDiam a h * B (Fintype.card (Cube N)) + Delta a h*B 3 := by
  intro x y ht
  have n0 : 0 < N := hn
  have p : 0 ≤ relError L := by unfold relError; positivity
  have u := alpha_nonneg p
  have v := beta_nonneg b q
  have hs : relError L < 1 := by
    by_contra! e
    have f := alpha_mono zero_le_one e
    have w : alpha 1 = 2 := by
      rw [alpha,show (1:ℝ)+3*1 = 2*2 by norm_num,bits_mul (by norm_num) (by norm_num)]
      have t : bits 2 = 1 := by rw [bits,div_self ln2pos.ne']
      rw [t]; norm_num
    change 0 < theta (alpha (relError L)) (beta b q) at ht
    unfold theta at ht
    linarith
  have nz := output_nonzero hn hq hs sum div
    (by rw [relError,div_mul_cancel₀ _ (by positivity : √(N:ℝ) ≠ 0)])
  apply (external b q hq Z U G L nz hu sum div ht).trans
  have l := excess_bound P.inhabited hn L
  have g := excess_bound P.inhabited hn (fun i => (G i:ℂ))
  have r := triangle_diameter a h
  have t : delta a h ≤ 3 * triangleDiam a h := by linarith [r.1,r.2.2.2]
  rw [coord_bits]
  apply add_le_add _ (mul_le_mul_of_nonneg_left (entropy_bound u v ht.le) (delta_positive a h).le)
  have f := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right t (B_nn hn)) (add_nonneg u v)
  unfold x y
  linarith [mul_le_mul_of_nonneg_left l u,mul_le_mul_of_nonneg_left g v]

theorem sublinear_beta {b q : ℕ → ℕ}
    (hq : ∀ᶠ n in atTop, 1 ≤ q n)
    (ratio : Tendsto (fun n => (b n:ℝ)/q n) atTop (𝓝 0)) :
    Tendsto (fun n => beta (b n) (q n)) atTop (𝓝 0) := by
  apply tendsto_const_nhds.squeeze' ratio
  · exact Eventually.of_forall fun _ => beta_nonneg _ _
  · filter_upwards [hq] with n h
    exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (show 0 < q n from h))
      (by simp)

/-- The displayed finite inequality (1.1) for the tensor powers of a
fixed target. D counts every coordinate, with zeros included. -/
def FixedEstimate (w diam Δ : ℝ) (D : ℕ) (b q : ℕ → ℕ) (ε P : ℕ → ℝ) :=
  ∀ᶠ n in atTop,
    let x := alpha (ε n)
    let y := beta (b n) (q n)
    0 < theta x y → theta x y * (n*w-P n) ≤ (x+y)*diam*B (D^n) + Δ*B 3

def PerCopyBound (w : ℝ) (P : ℕ → ℝ) :=
  ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ᶠ n in atTop, w-r n ≤ P n / n

variable {w diam Δ : ℝ} {D : ℕ} {b q m : ℕ → ℕ} {ε P C : ℕ → ℝ}

theorem fixed_estimate_limit (hq : ∀ᶠ n in atTop, 1 ≤ q n)
    (ratio : Tendsto (fun n => (b n:ℝ)/q n) atTop (𝓝 0))
    (small : Tendsto ε atTop (𝓝 0)) (finite : FixedEstimate w diam Δ D b q ε P) :
    PerCopyBound w P := by
  let x := fun n => alpha (ε n)
  let y := fun n => beta (b n) (q n)
  have u := alpha_limit small
  have v := sublinear_beta hq ratio
  have t := theta_limit small v
  have e := (tendsto_const_nhds (x := Δ*B 3)).div_atTop tendsto_natCast_atTop_atTop
  refine ⟨fun n => ((x n + y n)*diam*B D + Δ*B 3/n)/theta (x n) (y n),?_,?_⟩
  · simpa only [zero_add,zero_mul,div_one,x,y] using!
      ((((u.add v).mul_const diam).mul_const (B D)).add e).div t one_ne_zero
  · filter_upwards [eventually_gt_atTop 0,t.eventually (lt_mem_nhds zero_lt_one),finite]
      with n hn ht f
    have pn : (0:ℝ) < n := by positivity
    have pt : 0 < theta (x n) (y n) := ht
    have r : theta (x n) (y n) * (n*w-P n) ≤ (x n+y n)*diam*B (D^n)+Δ*B 3 := f ht
    rw [B_pow] at r
    rw [sub_le_comm,le_div_iff₀' pt]
    field_simp
    linarith

theorem PerCopyBound.extended_liminf (h : PerCopyBound w P) :
    (w : EReal) ≤ liminf (fun n => ((P n / n : ℝ) : EReal)) atTop := by
  obtain ⟨r,hr,le⟩ := h
  have t : Tendsto (fun n => w - r n) atTop (𝓝 w) := by simpa using hr.const_sub w
  exact (EReal.tendsto_coe.mpr t).liminf_eq.ge.trans
    (liminf_le_liminf (le.mono fun _ h => EReal.coe_le_coe_iff.mpr h))

theorem PerCopyBound.real_liminf (h : PerCopyBound w P)
    (bounded : IsBoundedUnder (· ≤ ·) atTop (fun n => P n / n)) :
    w ≤ liminf (fun n => P n / n) atTop := by
  obtain ⟨r,hr,le⟩ := h
  have t : Tendsto (fun n => w - r n) atTop (𝓝 w) := by simpa using hr.const_sub w
  exact t.liminf_eq.ge.trans (liminf_le_liminf le t.isBoundedUnder_ge bounded.isCoboundedUnder_ge)

theorem PerCopyBound.maximum (h : PerCopyBound w P)
    (price : ∀ᶠ n in atTop, P n ≤ C n + Δ*B (m n))
    (terms : Tendsto (fun n => B (m n) / (n:ℝ)) atTop (𝓝 0)) :
    ∃ loss : ℕ → ℝ, Tendsto (fun n => loss n / n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, n*w - loss n ≤ C n := by
  obtain ⟨r,hr,le⟩ := h
  refine ⟨fun n => (n:ℝ)*r n + Δ*B (m n),?_,?_⟩
  · have l := hr.add (terms.const_mul Δ)
    rw [mul_zero,zero_add] at l
    apply l.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [add_div,mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0),mul_div_assoc]
  · filter_upwards [eventually_gt_atTop 0,le,price] with n hn bnd upper
    linarith [(le_div_iff₀ (by positivity : (0:ℝ) < n)).mp bnd]
