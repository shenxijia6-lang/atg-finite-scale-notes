import ATG.Progression

namespace ATG
open Real
noncomputable section

theorem B_pow (d n : ℕ) : B (d^n) = n*B d := by
  unfold B bits
  rw [Nat.cast_pow,log_pow,mul_div_assoc]

@[simp] theorem B_two : B 2 = 1 := by
  unfold B bits
  rw [Nat.cast_ofNat,div_self ln2pos.ne']

theorem B_three : B 3 ≤ 2 := by
  have h := B_mono (show 0 < 3 by decide) (show 3 ≤ 2*2 by decide)
  rw [B_mul (by decide) (by decide),B_two] at h
  linarith

theorem B_reflect {x y : ℕ} (_hx : 0 < x) (hy : 0 < y) (h : B x ≤ B y) : x ≤ y := by
  by_contra! t
  exact (not_lt.mpr h) (div_lt_div_of_pos_right
    (log_lt_log (by positivity) (show (y:ℝ) < x by exact_mod_cast t)) ln2pos)

def dimension (t : ℝ) := ⌈√t⌉₊+1
def digitBits (t : ℝ) (k : ℕ) := max 1 ⌈(t-k+B k)/(2*k-2)⌉₊

theorem digit_steps {t : ℝ} (ht : 1 ≤ t) :
    let k := dimension t
    let p := digitBits t k
    2 ≤ k ∧ 1 ≤ p ∧ t ≤ k+(2*k-2)*(p:ℝ)-B k ∧
      (p:ℝ) ≤ 1 + √t/2 ∧ (k:ℝ) ≤ √t+2 ∧
      2*(B 3+k*(1+(p:ℝ))) ≤ t+6*√t+8+2*B 3 ∧
      t+6*√t+8+2*B 3 ≤ t+18*√t := by
  let k := dimension t
  let p := digitBits t k
  have hs := one_le_sqrt.mpr ht
  have he := sq_sqrt (by linarith : 0 ≤ t)
  have hl : √t+1 ≤ k := by
    unfold k dimension
    push_cast
    linarith [Nat.le_ceil (√t)]
  have hu : (k:ℝ) ≤ √t+2 := by
    unfold k dimension
    push_cast
    linarith [Nat.ceil_lt_add_one (sqrt_nonneg t)]
  have hk : (2:ℝ) ≤ k := by linarith
  have hkn : 2 ≤ k := by exact_mod_cast hk
  have kp : 0 < k := by omega
  have dp : (0:ℝ) < 2*k-2 := by linarith
  let z := (t-k+B k)/(2*k-2)
  have zle : z ≤ √t/2 := by
    apply (div_le_iff₀ dp).mpr
    have b : B k ≤ k := bits_le (by positivity)
    nlinarith
  have bot : z ≤ p := (Nat.le_ceil z).trans (Nat.cast_le.mpr (le_max_right _ _))
  have top : (p:ℝ) ≤ 1+√t/2 := by
    change (↑(max 1 ⌈z⌉₊) : ℝ) ≤ _
    rw [Nat.cast_max, Nat.cast_one]
    apply max_le (by linarith)
    rcases le_total 0 z with h|h
    · linarith [Nat.ceil_lt_add_one h]
    · rw [Nat.ceil_eq_zero.mpr h,Nat.cast_zero]; linarith
  refine ⟨hkn,le_max_left ..,?_,top,hu,?_,?_⟩
  · change t ≤ (k:ℝ) + (2*k-2)*p-B k
    linarith [(div_le_iff₀ dp).mp bot]
  · change 2*(B 3+(k:ℝ)*(1+p)) ≤ t+6*√t+8+2*B 3
    have bound := mul_le_mul hu (add_le_add_right top 1) (by positivity) (by positivity)
    nlinarith
  · linarith [B_three]

theorem digit_budget {t : ℝ} (ht : 1 ≤ t) :
    let k := dimension t
    let p := digitBits t k
    2 ≤ k ∧ 1 ≤ p ∧ t ≤ k+(2*k-2)*(p:ℝ)-B k ∧
      2*(B 3+k*(1+(p:ℝ))) ≤ t+18*√t := by
  obtain ⟨k,p,e,_,_,l,h⟩ := digit_steps ht
  exact ⟨k,p,e,l.trans h⟩

theorem layer_card {u k : ℕ} (hu : 0 < u) (hk : 2 ≤ k) :
    ∃ E : Finset ℕ, (∀ d ∈ E, 1 ≤ d ∧ d ≤ (2*u)^k) ∧
      ThreeAPFree (E : Set ℕ) ∧ (u:ℝ)^(k-2)/k ≤ E.card := by
  obtain ⟨S,hs,hap,c⟩ := sphere_set hu (by omega : 0 < k)
  obtain ⟨e,b,f⟩ := add_one_layer hs hap
  refine ⟨_,b,f,?_⟩
  rw [e,div_le_iff₀ (by positivity : (0:ℝ) < k)]
  have eq : u^k = u^(k-2)*u^2 := by rw [← pow_add,Nat.sub_add_cancel hk]
  rw [eq,← mul_assoc] at c
  exact_mod_cast Nat.le_of_mul_le_mul_right c (by positivity)

theorem extraction {K : ℕ} (hk : 1 ≤ K) :
    ∃ s : ℕ, 0 < s ∧ 2*B s ≤ B K+18*√(B K) ∧
      ∃ t : Tri (Fin K) s s s, ExactBlock t := by
  rcases hk.eq_or_lt with e|h
  · subst K
    exact ⟨1,by decide,by simp,tree 1,exact_tree _⟩
  have ht : 1 ≤ B K := B_two ▸ B_mono (by decide : 0 < 2) h
  let k := dimension (B K)
  let p := digitBits (B K) k
  let u : ℕ := 2^p
  let M := (2*u)^k
  obtain ⟨hkn,hp,bot,top⟩ := digit_budget ht
  have k0 : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) hkn
  have u0 : 0 < u := by unfold u; positivity
  have m0 : 0 < M := by unfold M; positivity
  obtain ⟨S,hs,hap,card⟩ := sphere_set u0 k0
  have sc : 0 < S.card := Nat.pos_of_mul_pos_right ((Nat.pow_pos u0).trans_le card)
  have bu : B u = p := by rw [show u = 2^p from rfl,B_pow,B_two,mul_one]
  have bm : B M = k*(1+(p:ℝ)) := by
    unfold M
    rw [B_pow,B_mul (by decide) u0,B_two,bu]
  have lower := B_mono (Nat.pow_pos u0) card
  rw [B_pow,B_mul sc (by positivity),B_mul k0 (by positivity),B_pow u 2,bu,Nat.cast_ofNat] at lower
  have cover : K ≤ M*S.card := by
    apply B_reflect hk (Nat.mul_pos m0 sc)
    rw [B_mul m0 sc,bm]
    change B K ≤ (k:ℝ)+(2*k-2)*p-B k at bot
    linarith
  refine ⟨3*M,by positivity,?_,sieve_block hs hap cover⟩
  rw [B_mul (by decide) m0,bm]
  exact top
