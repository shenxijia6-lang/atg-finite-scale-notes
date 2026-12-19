import ATG.DirectSum
import ATG.Entropy

/-!
Only the rules from the ordinary spectral points that enter the price
estimate are used here. No instance or existence assertion is postulated.
-/
namespace ATG
open Finset Real
noncomputable section

variable {a h : ℝ} {m N : ℕ}

theorem delta_positive (a h : ℝ) : 0 < Delta a h := by
  unfold Delta delta
  linarith [side_ge a h,side_ge (1-a) h]

def spectrum (S : Set (OrdinaryPoint a h)) (Z : Cube N → ℂ) :=
  sSup ((fun φ : OrdinaryPoint a h => Delta a h * bits (φ.val Z)) '' S)

theorem OrdinaryPoint.sum_bound (φ : OrdinaryPoint a h) (t : Fin m → Cube N → ℂ) :
    φ.val (fun p => ∑ i, t i p) ≤ ∑ i, φ.val (t i) := by
  classical
  rw [show (fun p => ∑ i, t i p) = ∑ i, t i by ext; simp]
  induction (univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp [φ.zero]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (φ.add _ _).trans (add_le_add le_rfl ih)

theorem spectrum_le {S : Set (OrdinaryPoint a h)} (hne : S.Nonempty) {C : ℝ}
    (hc : 0 ≤ C) {Z : Cube N → ℂ}
    (hZ : ∀ φ : OrdinaryPoint a h, φ.val Z ≤ (2:ℝ)^(C/Delta a h)) :
    spectrum S Z ≤ C := by
  apply csSup_le (hne.image _)
  rintro _ ⟨φ,_,rfl⟩
  have dp := delta_positive a h
  by_cases hz : Z = 0
  · simpa [hz,φ.zero,bits] using hc
  refine (mul_le_mul_of_nonneg_left (bits_mono (φ.pos Z hz) (hZ φ)) dp.le).trans_eq ?_
  unfold bits
  rw [log_rpow (by norm_num)]
  field_simp [ln2pos.ne']

def star {N : ℕ} (Z : Cube N → ℂ) : Tri (Fin N) N N 1 where
  left i l _ := endpoint i l
  right j _ r := endpoint j r
  out k i j := Z (i,j,k)

theorem star_value (Z : Cube N → ℂ) : (star Z).array = Z := by
  funext w
  obtain ⟨i,j,k⟩ := w
  simp only [Tri.array,Tri.value]
  rw [sum_eq_single i,sum_eq_single j]
  · simp [star,endpoint]
  · intro y _ hy; simp [star,endpoint,Ne.symm hy]
  · simp
  · intro x _ hx; simp [star,endpoint,Ne.symm hx]
  · simp

/-- The geometric expression in 8.1 for the single common label. -/
def centerBill (a h : ℝ) (N : ℕ) (o : ℝ × ℝ) :=
  B N * (side o.1 o.2 + side (o.1-1) o.2 + side (o.1-a) (o.2-h)) -
    Delta a h*B N

theorem center_at_C (a h : ℝ) (N : ℕ) :
    centerBill a h N (a,h) = delta a h * B N := by
  have e : side (a-1) h = side (1-a) h := by
    rw [show a-1 = -(1-a) by ring]; simp only [side,neg_sq]
  have z : side 0 0 = 0 := by simp [side]
  simp only [centerBill,e,sub_self,z,Delta,delta]
  ring

theorem center_realization {S : Set (OrdinaryPoint a h)} (hne : S.Nonempty)
    (hn : 0 < N) (Z : Cube N → ℂ) :
    max 0 (spectrum S Z - Delta a h * B N) ≤ centerBill a h N (a,h) := by
  have e := spectrum_le hne (cost_nonneg a h hn hn Nat.one_pos) (Z := Z)
    (fun φ => (star_value Z) ▸ φ.wire (star Z) hn hn Nat.one_pos)
  have d : 0 ≤ delta a h := by unfold delta; linarith [side_ge a h,side_ge (1-a) h]
  rw [center_at_C]
  refine max_le (mul_nonneg d (B_nn hn)) ?_
  unfold Delta delta cost3 at *
  rw [B_one] at e
  linarith

theorem excess_bound {S : Set (OrdinaryPoint a h)} (hne : S.Nonempty)
    (hn : 0 < N) (Z : Cube N → ℂ) :
    max 0 (spectrum S Z - Delta a h * B N) ≤ delta a h * B N :=
  (center_realization hne hn Z).trans_eq (center_at_C a h N)

theorem sum_price {S : Set (OrdinaryPoint a h)} (hne : S.Nonempty) (hm : 0 < m)
    {x y z : Fin m → ℕ} (t : ∀ i, Tri (Fin N) (x i) (y i) (z i))
    (hp : ∀ i, 0 < x i ∧ 0 < y i ∧ 0 < z i) {C : ℝ}
    (price : ∀ i, cost3 a h (x i) (y i) (z i) ≤ C) :
    spectrum S (fun p => ∑ i, (t i).array p) ≤ C + Delta a h*B m := by
  let i : Fin m := ⟨0,hm⟩
  have dp := delta_positive a h
  have cn := (cost_nonneg a h (hp i).1 (hp i).2.1 (hp i).2.2).trans (price i)
  apply spectrum_le hne (add_nonneg cn (mul_nonneg dp.le (B_nn hm)))
  intro φ
  apply (φ.sum_bound (fun j => (t j).array)).trans
  calc
    _ ≤ ∑ _j : Fin m, (2:ℝ)^(C/Delta a h) := by
      apply sum_le_sum
      intro j _
      apply (φ.wire (t j) (hp j).1 (hp j).2.1 (hp j).2.2).trans
      exact rpow_le_rpow_of_exponent_le (by norm_num) (div_le_div_of_nonneg_right (price j) dp.le)
    _ = _ := by
      rw [sum_const,card_fin,nsmul_eq_mul,add_div,mul_div_cancel_left₀ _ dp.ne',
        rpow_add (by norm_num : (0:ℝ) < 2),mul_comm]
      have e : (2:ℝ)^B m = m := by
        rw [B,bits,rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
          mul_div_cancel₀ _ ln2pos.ne',exp_log (by positivity)]
      rw [e]

theorem spectrum_zero {S : Set (OrdinaryPoint a h)} (hne : S.Nonempty) :
    spectrum S (0 : Cube N → ℂ) = 0 := by
  have e : (fun φ : OrdinaryPoint a h => Delta a h * bits (φ.val (0 : Cube N → ℂ))) '' S =
      {(0:ℝ)} := by
    ext z
    constructor
    · rintro ⟨φ,_,rfl⟩
      simp [φ.zero,bits]
    · rintro rfl
      obtain ⟨φ,h⟩ := hne
      exact ⟨φ,h,by simp [φ.zero,bits]⟩
  rw [spectrum,e,csSup_singleton]

theorem zero_excess {S : Set (OrdinaryPoint a h)} (hne : S.Nonempty) (hn : 0 < N) :
    max 0 (spectrum S (0 : Cube N → ℂ) - Delta a h * B N) = 0 := by
  rw [spectrum_zero hne]
  exact max_eq_left (sub_le_self _ (mul_nonneg (delta_positive a h).le (B_nn hn)))
