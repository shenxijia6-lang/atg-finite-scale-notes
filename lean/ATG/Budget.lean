import ATG.Limits
import Mathlib.Data.Int.ModEq

namespace ATG
noncomputable section
open Finset Filter Topology

def retain (N b : ℕ) (ε : ℝ) := ⌈(1-(2:ℝ)^(2*b)*ε^2)*N⌉₊
def block (R m : ℕ) := ⌈(R:ℝ)/m⌉₊

-- Z and L here store integer numerators over 2^b. Y and G are unscaled.
-- first is the first label of a coordinate (the other labels are unrestricted).
theorem project {N b q : ℕ} {ε : ℝ} {ι : Type} [Fintype ι]
    (first : ι → Fin N) (Y Z G L : ι → ℤ) (hq : 1 ≤ q)
    (grid : ∀ i, 2^b*Y i = Z i + 2^b*G i + L i)
    (div : ∀ i, 2^q ∣ G i)
    (energy : ∑ i, (L i : ℝ)^2 ≤ (2:ℝ)^(2*b)*ε^2*N) :
    ∃ S : Finset (Fin N), S.card = retain N b ε ∧
      ∀ i, first i ∈ S → L i = 0 ∧ ∃ t : ℤ, Z i = 2^b*t ∧ t ≡ Y i [ZMOD 2] := by
  classical
  let bad := univ.filter fun i => L i ≠ 0
  let gone := bad.image first
  have bound : (gone.card : ℝ) ≤ (2:ℝ)^(2*b)*ε^2*N := by
    calc
      _ ≤ (bad.card : ℝ) := by exact_mod_cast (card_image_le : gone.card ≤ bad.card)
      _ = ∑ _i ∈ bad, (1:ℝ) := by simp
      _ ≤ ∑ i ∈ bad, (L i : ℝ)^2 := by
        apply sum_le_sum
        intro i hi
        have h := (mem_filter.mp hi).2
        have t : (1:ℤ) ≤ (L i)^2 := by
          have p := sq_pos_of_ne_zero h
          omega
        exact_mod_cast t
      _ ≤ ∑ i, (L i : ℝ)^2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := energy
  have size : retain N b ε ≤ (univ \ gone).card := by
    have h : gone.card ≤ N := by simpa using card_le_univ gone
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      retain, Nat.ceil_le, Nat.cast_sub h]
    linarith
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq size
  refine ⟨S,hs,fun i hi => ?_⟩
  have t : L i = 0 := by
    by_contra hn
    exact (mem_sdiff.mp (hS hi)).2 (mem_image_of_mem first (mem_filter.mpr ⟨mem_univ i,hn⟩))
  refine ⟨t,Y i-G i,?_,?_⟩
  · rw [mul_sub]
    linarith [grid i]
  · rw [Int.modEq_iff_dvd, sub_sub_cancel]
    exact dvd_trans (by simpa using pow_dvd_pow (2:ℤ) hq : 2 ∣ (2:ℤ)^q) (div i)

-- In the application, the hypothesis follows from both bounds for D_out.
theorem seriesBudget {A R : ℕ}
    (h : ∀ t : ℝ, 0 < t → t < 1 → t^A ≤ (2-t)^R*t^R) : R ≤ A := by
  by_contra! hlt
  have lim : Tendsto (fun t : ℝ => (2-t)^R*t^(R-A)) (𝓝[>] 0) (𝓝 0) := by
    have z : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa [zero_pow (show R-A ≠ 0 by omega)] using
      (((z.const_sub 2).pow R).mul (z.pow (R-A)))
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, 1 ≤ (2-t)^R*t^(R-A) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds] with t ht ht'
    change 0 < t at ht
    apply (mul_le_mul_iff_left₀ (pow_pos ht A)).mp
    rw [one_mul,mul_assoc,← pow_add,Nat.sub_add_cancel hlt.le]
    exact h t ht ht'
  exact zero_lt_one.not_ge (ge_of_tendsto lim ev)

structure Terms (R m : ℕ) (a h F : ℝ) where
  x : Fin m → ℕ
  y : Fin m → ℕ
  z : Fin m → ℕ
  g : Fin m → ℕ
  ok : ∀ i, 0 < x i ∧ 0 < y i ∧ 0 < z i
  test : ∀ i j, j ≤ x i → j ≤ z i → g i ≤ (x i-j)*(z i-j)+j*y i
  budget : R ≤ ∑ i, g i
  price : ∀ i, cost3 a h (x i) (y i) (z i) ≤ F

theorem Terms.pick {R m : ℕ} {a h F : ℝ} (t : Terms R m a h F)
    (hr : 1 ≤ R) (hm : 1 ≤ m) :
    ∃ x y z, Cap (block R m) x y z ∧ cost3 a h x y z ≤ F := by
  obtain ⟨i,hi⟩ := selectTerm hm t.g t.budget
  obtain ⟨x,y,z⟩ := t.ok i
  have r0 : 0 < R := hr
  have m0 : 0 < m := hm
  exact ⟨_,_,_,⟨Nat.ceil_pos.mpr (by positivity),x,y,z,
    fun j l u => hi.trans (t.test i j l u)⟩,t.price i⟩

theorem finiteBounds {N b m : ℕ} {ε a h F : ℝ}
    (ha : 0 < a) (hb : a < 1) (hm : 1 ≤ m) (hr : 1 ≤ retain N b ε)
    (t : Terms (retain N b ε) m a h F)
    (tree : F ≤ (1+2*delta a h)*B (block (retain N 0 ε) m)) :
    let K := block (retain N b ε) m
    (1+delta a h)*B K ≤ F ∧
    (0 < delta a h → delta a h ≤ mu a/20 →
      (1+delta a h)*B K + delta a h*min (B K) (bits (mu a/(20*delta a h))) ≤ F) ∧
    (K = block (retain N 0 ε) m → delta a h ≤ mu a/(20*K) →
      F = (1+2*delta a h)*B K) := by
  obtain ⟨x,y,z,c,l⟩ := t.pick hr hm
  exact ⟨(c.lower ha hb h).trans l, fun p s => (c.finite ha hb p s).trans l,
    fun eq s => le_antisymm (eq.symm ▸ tree) ((c.tree ha hb h s).trans l)⟩
