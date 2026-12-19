import ATG.Spectral

/-!
The only external comparison premise for the general two-error lower
bound is the specialization of A, Theorem 8.1, to the three-point diagonal.
All assertions using it take a proof explicitly.
-/
namespace ATG
open Finset Real
noncomputable section

def relError {N : ℕ} (L : Cube N → ℂ) := √(∑ i, ‖L i‖^2)/√N

def Comparison81 {a h : ℝ} (P : PlaneSpectrum a h) (N : ℕ) : Prop :=
  let S := P.points
  ∀ (b q : ℕ) (_ : 1 ≤ q) (Z : Cube N → ℂ) (U G : Cube N → ℤ) (L : Cube N → ℂ),
      Z ≠ 0 → (∀ i, Z i = (U i : ℂ)/2^b) → (∀ i, (diagonal3 N i : ℂ) = Z i + (G i : ℂ) + L i) →
      (∀ i, 2^q ∣ G i) →
      let x := alpha (relError L)
      let y := beta b q
      let w := Delta a h * B N
      let excess := fun A => max 0 (spectrum S A - w)
      0 < theta x y →
        theta x y*(w-spectrum S Z) ≤ x*excess L + y*excess (fun p => (G p : ℂ)) +
          Delta a h*entropy x y

variable {N m b q : ℕ} {ε a h : ℝ} {noG : Bool}

theorem output_nonzero (hn : 0 < N) (hq : 1 ≤ q) (hs : ε < 1)
    {Z L : Cube N → ℂ} {G : Cube N → ℤ}
    (hg : ∀ i, (diagonal3 N i : ℂ) = Z i + (G i : ℂ) + L i)
    (hd : ∀ i, 2^q ∣ G i) (hl : √(∑ i, ‖L i‖^2) ≤ ε*√N) : Z ≠ 0 := by
  rintro rfl
  let f : Fin N ↪ Cube N := ⟨fun i => (i,i,i),fun _ _ h => congrArg Prod.fst h⟩
  have lo (i : Fin N) : 1 ≤ ‖L (f i)‖^2 := by
    have h : 2 ∣ G (f i) := dvd_trans (by simpa using pow_dvd_pow (2:ℤ) hq : 2 ∣ (2:ℤ)^q) (hd _)
    have diff : 1-G (f i) ≠ 0 := by omega
    have e : L (f i) = ((1-G (f i) : ℤ) : ℂ) := by
      push_cast
      have v : (1:ℂ) = (G (f i) : ℂ) + L (f i) := by
        simpa [f,diagonal3,diag3] using hg (f i)
      rw [eq_sub_iff_add_eq,add_comm]; exact v.symm
    rw [e,Complex.norm_intCast, ← Int.cast_abs]
    have t : (1:ℝ) ≤ ↑|1-G (f i)| := by exact_mod_cast Int.one_le_abs diff
    nlinarith
  have p : (N:ℝ) ≤ ∑ i, ‖L i‖^2 := by
    calc
      _ = ∑ _i : Fin N, (1:ℝ) := by simp
      _ ≤ ∑ i : Fin N, ‖L (f i)‖^2 := sum_le_sum fun i _ => lo i
      _ = ∑ i ∈ univ.map f, ‖L i‖^2 := by rw [sum_map]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  exact (not_lt.mpr ((sqrt_le_sqrt p).trans hl))
    (mul_lt_of_lt_one_left (by positivity) hs)

def loss (a h : ℝ) (N : ℕ) (x y : ℝ) :=
  ((x+y)*(delta a h*B N)+Delta a h*entropy x y)/theta x y

theorem triangle_lower (ha : 0 < a) (hb : a < 1) (hn : 1 ≤ N) (hm : 1 ≤ m) (hq : 1 ≤ q)
    (he : 0 ≤ ε) (hs : ε < 1) (noG : Bool)
    (ht : 0 < theta (alpha ε) (beta b q))
    (P : PlaneSpectrum a h) (external : Comparison81 P N) :
    Delta a h*(B N-B m) - loss a h N (alpha ε) (beta b q) ≤ triMin a noG N m b q ε h := by
  obtain ⟨x,y,z,t,hp,adm,price⟩ := (tri_attained (b := b) (q := q) (noG := noG)
    ha hb hn hm he hs h).1
  let Z := fun p => ∑ i, (t i).array p
  obtain ⟨U,G,L,hu,hg,hd,_,hl⟩ := (meets_iff he).mp adm
  have nz := output_nonzero (Z := Z) hn hq hs hg hd hl
  have el : 0 ≤ relError L := by unfold relError; positivity
  have eu : relError L ≤ ε := (div_le_iff₀ (by positivity : 0 < √(N:ℝ))).mpr hl
  have p := alpha_nonneg el
  have v := alpha_mono el eu
  have q0 := beta_nonneg b q
  have t0 : 0 < theta (alpha (relError L)) (beta b q) := by unfold theta at *; linarith
  let S := P.points
  have ne : S.Nonempty := P.inhabited
  have lower := external b q hq Z U G L nz hu hg hd t0
  have upper := sum_price ne hm t hp price
  have r : Delta a h * B N - spectrum S Z ≤ loss a h N (alpha (relError L)) (beta b q) := by
    unfold loss
    apply (le_div_iff₀' t0).mpr
    exact lower.trans (by
      rw [add_mul]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (excess_bound ne hn L) p)
        (mul_le_mul_of_nonneg_left (excess_bound ne hn _) q0)) le_rfl)
  have a1 : Delta a h * B N - spectrum S Z ≤ loss a h N (alpha ε) (beta b q) :=
    r.trans (loss_ratio_mono p q0 v ht (mul_nonneg (coefficients ha hb h).1 (B_nn hn))
      (delta_positive a h).le)
  change spectrum S Z ≤ triMin a noG N m b q ε h + Delta a h*B m at upper
  linarith
