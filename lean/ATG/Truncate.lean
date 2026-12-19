import ATG.Grouping
import ATG.Models

namespace ATG
open Finset
noncomputable section

variable {N m b q R : ℕ} {ε : ℝ} {noG : Bool}

theorem first_labels (h : R ≤ N) :
    (univ.filter (fun i : Fin N => i.val < R)).card = R := by
  have eq : univ.filter (fun i : Fin N => i.val < R) = univ.map (Fin.castLEEmb h) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro hi; exact ⟨⟨i.val,hi⟩,rfl⟩
    · rintro ⟨a,rfl⟩; exact a.isLt
  rw [eq,card_map,card_fin]

def kept {J : Type} (R : ℕ) (first : J → Fin N) (Y : J → ℤ) (i : J) : ℤ :=
  if (first i).val < R then Y i else 0

theorem meets_kept {J : Type} [Fintype J] (first : J → Fin N) (diag : Fin N → J)
    (Y : J → ℤ) (hy : ∀ i, Y i ≠ 0 → Y i = 1 ∧ diag (first i) = i)
    (hR : R ≤ N) (hmiss : (↑(N-R) : ℝ) ≤ ε^2*N)
    {Z : J → ℂ} (hZ : ∀ i, Z i = (kept R first Y i : ℂ)) :
    Meets N b q ε noG Y Z := by
  classical
  let D := kept R first Y
  let s := (univ.filter fun a : Fin N => a.val < R)ᶜ
  have sc : s.card = N-R := by rw [show s = _ from rfl, card_compl,first_labels hR,Fintype.card_fin]
  have en : ∑ i, ((Y i : ℝ) - D i)^2 ≤ ε^2*N := by
    calc
      _ ≤ ∑ i : J, if i ∈ s.image diag then (1:ℝ) else 0 := by
        apply sum_le_sum
        intro i _
        by_cases h : (first i).val < R
        · simp [D,kept,h]; split <;> norm_num
        by_cases a : Y i = 0
        · simp [D,kept,a]; split <;> norm_num
        obtain ⟨t,d⟩ := hy i a
        have m : i ∈ s.image diag := mem_image.mpr ⟨first i,by simpa [s] using h,d⟩
        simp [m,t,D,kept,h]
      _ = ((s.image diag).card : ℝ) := by rw [sum_boole]; congr 2; ext; simp
      _ ≤ (↑(N-R) : ℝ) := by exact_mod_cast (card_image_le.trans sc.le)
      _ ≤ _ := hmiss
  refine ⟨fun i => 2^b*D i, 0, fun i => 2^b*(Y i-D i), ?_, ?_,
    fun _ => dvd_zero _, fun _ => rfl, ?_⟩
  · intro i; rw [hZ]; push_cast; rfl
  · intro i; simp only [Pi.zero_apply]; ring
  · simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_sub, mul_pow, ← mul_sum,
      ← pow_mul, Nat.mul_comm b 2]
    rw [mul_assoc ((2:ℝ)^(2*b))]
    exact mul_le_mul_of_nonneg_left en (by positivity)

theorem truncated_three (he : 0 ≤ ε) (hs : ε < 1) (hn : 0 < N)
    {Z : Cube N → ℂ} (hZ : ∀ i j k, Z (i,j,k) =
      if i.val < retain N 0 ε ∧ i = k ∧ j = k then 1 else 0) :
    Meets N b q ε noG (diagonal3 N) Z := by
  have w := omitted he hs hn
  refine meets_kept Prod.fst (fun i => (i,i,i)) (diagonal3 N) ?_ w.2.1 w.2.2 ?_
  · rintro ⟨i,j,k⟩
    simp [diagonal3,diag3]
    grind
  · rintro ⟨i,j,k⟩
    rw [hZ]
    simp [kept,diagonal3,diag3,ite_and]

theorem truncated_four (he : 0 ≤ ε) (hs : ε < 1) (hn : 0 < N)
    {Z : Hyper N → ℂ} (hZ : ∀ i j k l, Z (i,j,k,l) =
      if i.val < retain N 0 ε ∧ i = j ∧ j = k ∧ k = l then 1 else 0) :
    Meets N 0 q ε noG (diagonal4 N) Z := by
  have w := omitted he hs hn
  refine meets_kept Prod.fst (fun i => (i,i,i,i)) (diagonal4 N) ?_ w.2.1 w.2.2 ?_
  · rintro ⟨i,j,k,l⟩
    simp [diagonal4]
    grind
  · rintro ⟨i,j,k,l⟩
    rw [hZ]
    simp [kept,diagonal4,ite_and]

theorem block_cover (hr : 0 < R) (hm : 0 < m) :
    0 < block R m ∧ R ≤ m * block R m ∧ block R m ≤ R := by
  have p : (0:ℝ) < m := by positivity
  have l : (1:ℝ) ≤ m := by exact_mod_cast hm
  unfold block
  refine ⟨Nat.ceil_pos.mpr (by positivity),?_,Nat.ceil_le.mpr (div_le_self (by positivity) l)⟩
  have h := (div_le_iff₀ p).mp (Nat.le_ceil ((R:ℝ)/m))
  rw [mul_comm] at h
  exact_mod_cast h

theorem label_code (N : ℕ) (hr : 0 < R) (hm : 0 < m) :
    ∃ f : Fin N → Fin m × Fin (block R m), ∀ i j : Fin N, i.val < R → j.val < R →
      (f i = f j ↔ i = j) := by
  have w := block_cover hr hm
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin R) ≤ Fintype.card (Fin m × Fin (block R m)) by simpa using w.2.1)
  refine ⟨fun i => g (if h : i.val < R then ⟨i.val,h⟩ else ⟨0,hr⟩),?_⟩
  intro i j hi hj
  simp [hi,hj, g.injective.eq_iff,Fin.ext_iff]
