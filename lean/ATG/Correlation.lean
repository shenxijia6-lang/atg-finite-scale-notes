import ATG.Comparison
import ATG.ComplexLine

namespace ATG
open Real Finset
noncomputable section

variable {N m b q : ℕ} {a h ε : ℝ}

def diagVec (N : ℕ) : EuclideanSpace ℂ (Cube N) :=
  WithLp.toLp 2 (fun i => (diagonal3 N i : ℂ))

theorem diag_norm_sq (N : ℕ) : ‖diagVec N‖^2 = N := by
  rw [EuclideanSpace.norm_sq_eq]
  exact diagonal_norm3 N

def cosineSq (Z : Cube N → ℂ) : ℝ :=
  let X : EuclideanSpace ℂ (Cube N) := WithLp.toLp 2 Z
  ‖inner ℂ (diagVec N) X‖^2 / ((N:ℝ)*‖X‖^2)

theorem cosine_bound (hn : 1 ≤ N) (he : 0 ≤ ε) (hs : ε < 1)
    {Z : Cube N → ℂ} (hl : ‖diagVec N - WithLp.toLp 2 Z‖ ≤ ε * √N) :
    1-ε^2 ≤ cosineSq Z := by
  have e : ‖diagVec N‖ = √N := by
    rw [← diag_norm_sq,Real.sqrt_sq (norm_nonneg _)]
  have np : 0 < N := hn
  have pos : 0 < ‖diagVec N‖ := e.symm ▸ (by positivity : 0 < √(N:ℝ))
  have err : ‖diagVec N - WithLp.toLp 2 Z‖ ≤ ε*‖diagVec N‖ :=
    hl.trans (mul_le_mul_of_nonneg_left e.ge he)
  have r := (project_cosine pos hs err).2.2
  rw [absoluteCosine,div_pow,mul_pow,diag_norm_sq] at r
  exact r

def Comparison83 {a h : ℝ} (P : PlaneSpectrum a h) (N : ℕ) : Prop :=
  2 ≤ N → ∀ Z : Cube N → ℂ, 0 < cosineSq Z →
    Delta a h*B N ≤ spectrum P.points Z + Delta a h*bits (cosineSq Z)⁻¹

theorem correlation_lower (hn : 1 ≤ N) (hm : 1 ≤ m) (he : 0 ≤ ε) (hs : ε < 1)
    (P : PlaneSpectrum a h) (external : Comparison83 P N)
    {x y z : Fin m → ℕ} (t : ∀ i, Tri (Fin N) (x i) (y i) (z i))
    (hp : ∀ i, 0 < x i ∧ 0 < y i ∧ 0 < z i) {C : ℝ}
    (price : ∀ i, cost3 a h (x i) (y i) (z i) ≤ C)
    (err : ‖diagVec N - WithLp.toLp 2 (fun p => ∑ i, (t i).array p)‖ ≤ ε*√N) :
    Delta a h*bits ((1-ε^2)*N/m) ≤ C := by
  let Z := fun p => ∑ i, (t i).array p
  have p : 0 < 1-ε^2 := by nlinarith
  have n0 : 0 < N := hn
  have m0 : 0 < m := hm
  have g := cosine_bound hn he hs (Z := Z) err
  have cg := p.trans_le g
  by_cases n2 : 2 ≤ N
  · have c := external n2 Z cg
    have upper : spectrum P.points Z ≤ C + Delta a h*B m := sum_price P.inhabited hm t hp price
    rw [bits_div (by positivity) (by positivity),bits_mul p (by positivity)]
    have b : bits (cosineSq Z)⁻¹ = -bits (cosineSq Z) := by
      unfold bits; rw [log_inv,neg_div]
    rw [b] at c
    change Delta a h*(bits (1-ε^2)+B N-B m) ≤ C
    linarith [mul_le_mul_of_nonneg_left (bits_mono p g) (delta_positive a h).le]
  · have low : 0 ≤ C :=
      let i : Fin m := ⟨0,hm⟩
      (cost_nonneg a h (hp i).1 (hp i).2.1 (hp i).2.2).trans (price i)
    have hn1 : N = 1 := by omega
    have up : (1-ε^2)*N/m ≤ (1:ℝ) := by
      rw [div_le_iff₀ (by positivity : (0:ℝ) < m),hn1,Nat.cast_one,mul_one,one_mul]
      linarith [show (1:ℝ) ≤ m by exact_mod_cast hm,sq_nonneg ε]
    have t0 := bits_mono (by positivity) up
    simp [bits] at t0
    exact (mul_nonpos_of_nonneg_of_nonpos (delta_positive a h).le t0).trans low

theorem noG_lower (ha : 0 < a) (hb : a < 1) (hn : 1 ≤ N) (hm : 1 ≤ m)
    (he : 0 ≤ ε) (hs : ε < 1) (P : PlaneSpectrum a h) (external : Comparison83 P N) :
    Delta a h*bits ((1-ε^2)*N/m) ≤ triMin a true N m b q ε h := by
  obtain ⟨x,y,z,t,hp,adm,pr⟩ := (tri_attained (b := b) (q := q) (noG := true)
    ha hb hn hm he hs h).1
  obtain ⟨_,G,L,_,hg,_,h0,hl⟩ := (meets_iff he).mp adm
  have eq : diagVec N - WithLp.toLp 2 (fun p => ∑ i, (t i).array p) =
      (WithLp.toLp 2 L : EuclideanSpace ℂ (Cube N)) := by
    ext p
    change (diagonal3 N p : ℂ) - ∑ i, (t i).value p.1 p.2.1 p.2.2 = L p
    rw [hg,h0 rfl]; simp
  apply correlation_lower hn hm he hs P external t hp pr
  rw [eq,EuclideanSpace.norm_eq]
  exact hl
