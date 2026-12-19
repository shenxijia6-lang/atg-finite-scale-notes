import Gap
import Endpoint
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum

/-! Natural-log units are used in this file. Multiplying every cost in the
    note by log 2 leaves all inequalities and equality cases unchanged. -/
namespace ATGSupplement
open Matrix Real
open scoped Kronecker
noncomputable section

def Single (N x y z : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧
  ∃ (A : Matrix (Fin N) (Fin x × Fin z) ℂ)
    (B : Matrix (Fin y × Fin z) (Fin N) ℂ)
    (M : (Fin N → ℂ) → Matrix (Fin x) (Fin y) ℂ),
    ∀ t, A * (M t ⊗ₖ (1 : Matrix (Fin z) (Fin z) ℂ)) * B = diagonal t

def cost (l r : ℝ) (x y z : ℕ) := l * log (x : ℝ) + r * log (y : ℝ) + log (z : ℝ)

variable {N x y z : ℕ}

theorem tree_single (hN : 0 < N) : Single N N N 1 := by
  let A : Matrix (Fin N) (Fin N × Fin 1) ℂ :=
    of fun a i => if a = i.1 then 1 else 0
  let B : Matrix (Fin N × Fin 1) (Fin N) ℂ :=
    of fun i b => if i.1 = b then 1 else 0
  refine ⟨hN, hN, by decide, A, B, diagonal, ?_⟩
  intro t
  ext a b
  simp [Matrix.mul_apply, A, B, Fintype.sum_prod_type]

lemma Single.cuts (h : Single N x y z) :
    N ≤ x*z ∧ N ≤ y*z ∧ N ≤ x*y := by
  obtain ⟨_,_,_,A,B,M,h⟩ := h
  let E := (1 : Matrix (Fin z) (Fin z) ℂ)
  have hx : A * ((M (fun _ => 1) ⊗ₖ E) * B) = 1 :=
    (Matrix.mul_assoc ..).symm.trans ((h _).trans diagonal_one)
  have hy : A * (M (fun _ => 1) ⊗ₖ E) * B = 1 := (h _).trans diagonal_one
  refine ⟨by simpa using card_le_split _ _ hx, by simpa using card_le_split _ _ hy, ?_⟩
  let Φ : Matrix (Fin x) (Fin y) ℂ →ₗ[ℂ] (Fin N → ℂ) := {
    toFun := fun W i => (A * (W ⊗ₖ E) * B) i i
    map_add' := by
      intro W V
      funext i
      simp only [add_kronecker, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Pi.add_apply]
    map_smul' := by
      intro c W
      funext i
      simp only [smul_kronecker, Matrix.mul_smul, Matrix.smul_mul,
        RingHom.id_apply, Pi.smul_apply, Matrix.smul_apply] }
  have surj : Function.Surjective Φ := by
    intro t
    refine ⟨M t, ?_⟩
    funext i
    change (A * (M t ⊗ₖ (1 : Matrix (Fin z) (Fin z) ℂ)) * B) i i = _
    rw [h, diagonal_apply_eq]
  have hdim := LinearMap.finrank_le_finrank_of_surjective surj
  simpa [Module.finrank_matrix, Module.finrank_pi] using hdim

lemma Single.gap (h : Single N x y z) (hz : 2 ≤ z) :
    N ≤ 10*((x*z-N)+(y*z-N)) := by
  obtain ⟨_,_,_,A,B,M,h⟩ := h
  exact (triangle_gap hz A B M h).2.2

theorem product_gap (hN : 0 < N) (h : Single N x y z) (hz : 2 ≤ z) :
    log (11/10) + 2 * log (N : ℝ) ≤
      log (x : ℝ) + log (y : ℝ) + 2 * log (z : ℝ) := by
  have ⟨hxz,hyz,_⟩ := h.cuts
  have hgap := h.gap hz
  have h1 : N + 10*N + 10*N ≤ 10*(x*z+y*z) := by omega
  have h2 : 11*N*N ≤ 10*((x*z)*(y*z)) := by
    nlinarith [Nat.mul_le_mul_right N h1, Nat.zero_le ((x*z-N)*(y*z-N)),
      Nat.mul_le_mul (show N ≤ x*z from hxz) hyz, Nat.mul_le_mul_right (x*z-N) hyz,
      Nat.sub_add_cancel hxz, Nat.sub_add_cancel hyz]
  have hr : (11/10 : ℝ)*N*N ≤ (x:ℝ)*z*((y:ℝ)*z) := by
    have hh : (11:ℝ)*N*N ≤ 10*((x:ℝ)*z*((y:ℝ)*z)) := by exact_mod_cast h2
    linarith
  obtain ⟨hx,hy,hz',_⟩ := h
  have hlog := Real.log_le_log (by positivity) hr
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at hlog
  linarith


/-- At the midpoint the sufficient condition depends on the height and
    the number of bits separately. -/
theorem midpoint_tree {δ : ℝ} (hN : 0 < N) (hd : 0 ≤ δ)
    (hsmall : 2*δ*log (N : ℝ) < log (11/10))
    (h : Single N x y z)
    (hc : cost (1/2+δ) (1/2+δ) x y z ≤ 2*(1/2+δ)*log (N : ℝ)) :
    x = N ∧ y = N ∧ z = 1 := by
  let l := 1/2+δ
  have hl : 0 < l := by unfold l; positivity
  change l * log (x : ℝ) + l * log (y : ℝ) + log (z : ℝ) ≤ 2*l*log (N : ℝ) at hc
  have hx := h.1
  have hy := h.2.1
  have hz := h.2.2.1
  have ⟨hxz,hyz,hxy⟩ := h.cuts
  by_cases hz2 : 2 ≤ z
  · have hg := product_gap hN h hz2
    have hxy' : (N:ℝ) ≤ (x:ℝ)*(y:ℝ) := by exact_mod_cast hxy
    have hlxy := Real.log_le_log (by positivity) hxy'
    rw [Real.log_mul (by positivity) (by positivity)] at hlxy
    have hlogz : log (z : ℝ) ≤ l * log (N:ℝ) := by
      linarith [mul_le_mul_of_nonneg_left hlxy hl.le]
    have hneg := mul_lt_mul_of_pos_left hsmall hl
    have hmul := mul_le_mul_of_nonneg_left hg hl.le
    have hz' := mul_le_mul_of_nonneg_left hlogz hd
    dsimp only [l] at hneg hmul hz' hc
    exfalso
    linarith
  have hz1 : z = 1 := by omega
  subst z
  simp only [Nat.mul_one] at hxz hyz
  simp only [Nat.cast_one, Real.log_one, add_zero] at hc
  have h1 := Real.log_le_log (by positivity) (show (N:ℝ) ≤ x by exact_mod_cast hxz)
  have h2 := Real.log_le_log (by positivity) (show (N:ℝ) ≤ y by exact_mod_cast hyz)
  refine ⟨?_, ?_, rfl⟩
  · by_contra! he
    have hh := Real.log_lt_log (by positivity)
      (show (N:ℝ) < x by exact_mod_cast (show N < x by omega))
    linarith [mul_lt_mul_of_pos_left hh hl, mul_le_mul_of_nonneg_left h2 hl.le]
  · by_contra! he
    have hh := Real.log_lt_log (by positivity)
      (show (N:ℝ) < y by exact_mod_cast (show N < y by omega))
    linarith [mul_lt_mul_of_pos_left hh hl, mul_le_mul_of_nonneg_left h1 hl.le]

lemma exp_envelope (n : ℕ) (hn : 16 ≤ n) : 16*(n:ℝ) ≤ √((2:ℝ)^n) := by
  have haux : (16*(n:ℝ))^2 ≤ (2:ℝ)^n := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      push_cast
      rw [pow_succ (2:ℝ) n]
      have hh : (16:ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [sq_nonneg ((n:ℝ)-16)]
  have hs := Real.sq_sqrt (show 0 ≤ (2:ℝ)^n by positivity)
  nlinarith [Real.sqrt_nonneg ((2:ℝ)^n)]

lemma exp_cost_condition (n : ℕ) (hn : 16 ≤ n) :
    2*(1/√((2:ℝ)^n))*log ((2^n:ℕ):ℝ) < log (11/10) := by
  have hpow := exp_envelope n hn
  have hs : 0 < √((2:ℝ)^n) := by positivity
  have hh : 2*(1/√((2:ℝ)^n))*n ≤ (1:ℝ)/8 := by
    field_simp
    linarith
  have hl : log 2 < 8*log (11/10) := by
    have t := Real.log_lt_log (by norm_num) (show (2:ℝ) < (11/10)^8 by norm_num)
    rw [Real.log_pow] at t
    norm_num at t
    exact t
  push_cast
  rw [Real.log_pow]
  linarith [mul_le_mul_of_nonneg_right hh (Real.log_pos (show (1:ℝ)<2 by norm_num)).le]

/-- The entire tail has only the two equal non-bypass wire widths as optimum. -/
theorem question_five (n : ℕ) (hn : 16 ≤ n) :
    let N := 2^n
    let l := 1/2 + 1/√((2:ℝ)^n)
    Single N N N 1 ∧ cost l l N N 1 = 2*l*log (N:ℝ) ∧
      ∀ x y z, Single N x y z → cost l l x y z ≤ 2*l*log (N:ℝ) →
        x=N ∧ y=N ∧ z=1 := by
  dsimp only
  refine ⟨tree_single (by positivity), ?_, ?_⟩
  · simp only [cost, Nat.cast_one, Real.log_one]; ring
  · intro x y z h hc
    exact midpoint_tree (by positivity) (by positivity) (exp_cost_condition n hn) h hc

#print axioms ATGSupplement.question_five

