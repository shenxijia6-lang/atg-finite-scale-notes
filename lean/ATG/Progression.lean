import ATG.Optimal
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

namespace ATG
open Finset
noncomputable section

variable {u k M K : ℕ}

theorem radix_bound {x : Fin k → ℕ} (h : ∀ i, x i < u) :
    Behrend.map u x < u^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have t := ih (x := x ∘ Fin.succ) (fun i => h _)
    rw [Behrend.map_succ', pow_succ]
    nlinarith [h 0,Nat.mul_le_mul_right u (show Behrend.map u (x ∘ Fin.succ)+1 ≤ u^k from t)]

-- The squared-norm layers are indexed by a set of size at most k*u^2.
theorem layer_bound (hk : 0 < k) {j : ℕ} (hn : (Behrend.sphere k u j).Nonempty) :
    j < k*u^2 := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨hb,rfl⟩ := Finset.mem_filter.mp hx
  haveI : NeZero k := ⟨hk.ne'⟩
  have h := sum_lt_sum_of_nonempty (s := univ) univ_nonempty
    (f := fun i => x i ^ 2) (g := fun _ => u^2)
    (fun i _ => by have := Behrend.mem_box.mp hb i; nlinarith)
  simpa using h

theorem largest_layer (hu : 0 < u) (hk : 0 < k) :
    ∃ j < k*u^2, (∀ l, (Behrend.sphere k u l).card ≤ (Behrend.sphere k u j).card) ∧
      ((u^k:ℕ) : ℝ)/(k*u^2:ℕ) ≤ (Behrend.sphere k u j).card := by
  obtain ⟨j,hj,best⟩ := exists_max_image (range (k*u^2))
    (fun l => (Behrend.sphere k u l).card) (nonempty_range_iff.mpr (by positivity))
  have best' (l : ℕ) : (Behrend.sphere k u l).card ≤ (Behrend.sphere k u j).card := by
    by_cases n : (Behrend.sphere k u l).Nonempty
    · exact best l (mem_range.mpr (layer_bound hk n))
    · rw [not_nonempty_iff_eq_empty.mp n,card_empty]; omega
  obtain ⟨l,hl⟩ := Behrend.exists_large_sphere k u
  exact ⟨j,mem_range.mp hj,best',hl.trans (Nat.cast_le.mpr (best' l))⟩

theorem sphere_energy {j : ℕ} {x : Fin k → ℕ} (hx : x ∈ Behrend.sphere k u j) :
    ∑ i, (x i:ℝ)^2 = (j:ℝ) := by
  exact_mod_cast (mem_filter.mp hx).2

theorem strict_midpoint {j : ℕ} {x y : Fin k → ℕ} (hx : x ∈ Behrend.sphere k u j)
    (hy : y ∈ Behrend.sphere k u j) (ne : x ≠ y) :
    (∑ i, (((x i:ℝ)+y i)/2)^2) < (j:ℝ) := by
  have f : ∃ i, x i ≠ y i := Function.ne_iff.mp ne
  obtain ⟨i,hi⟩ := f
  calc
    _ < ∑ i, ((x i:ℝ)^2 + (y i:ℝ)^2)/2 := by
      refine sum_lt_sum (fun i _ => ?_) ⟨i,mem_univ _,?_⟩
      · nlinarith [sq_nonneg ((x i:ℝ)-y i)]
      · have h : (x i:ℝ) ≠ y i := by exact_mod_cast hi
        nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h)]
    _ = _ := by rw [← sum_div,sum_add_distrib,sphere_energy hx,sphere_energy hy]; ring

theorem layer_free (k u j : ℕ) : ThreeAPFree (Behrend.sphere k u j : Set (Fin k → ℕ)) := by
  intro x hx z hz y hy e
  by_cases ne : x = y
  · subst y
    ext i
    have h := congrFun e i
    simp only [Pi.add_apply] at h
    omega
  have eq (i : Fin k) : ((x i:ℝ)+y i)/2 = z i := by
    have h := congrFun e i
    simp only [Pi.add_apply] at h
    have h' : (x i:ℝ)+y i = z i + (z i:ℝ) := by exact_mod_cast h
    linarith
  have lt := strict_midpoint hx hy ne
  simp_rw [eq] at lt
  rw [sphere_energy hz] at lt
  exact (lt_irrefl _ lt).elim

theorem digits_no_carry {j : ℕ} {x y : Fin k → ℕ} (hx : x ∈ Behrend.sphere k u j)
    (hy : y ∈ Behrend.sphere k u j) (i : Fin k) : x i + y i < 2*u := by
  rw [two_mul]
  exact Nat.add_lt_add (Behrend.mem_box.mp (Behrend.sphere_subset_box hx) i)
    (Behrend.mem_box.mp (Behrend.sphere_subset_box hy) i)

theorem encoded_layer (hu : 0 < u) (hk : 0 < k) :
    ∃ j < k*u^2, (∀ l, (Behrend.sphere k u l).card ≤ (Behrend.sphere k u j).card) ∧
      let S := (Behrend.sphere k u j).image (Behrend.map (2*u))
      (∀ d ∈ S, d < (2*u)^k) ∧ ThreeAPFree (S : Set ℕ) ∧
      u^k ≤ S.card * (k*u^2) ∧ S.card = (Behrend.sphere k u j).card := by
  obtain ⟨s,hs,best,h⟩ := largest_layer hu hk
  let H := Behrend.sphere k u s
  have digit (x) (hx : x ∈ H) (i : Fin k) : x i < u :=
    Behrend.mem_box.mp (Behrend.sphere_subset_box hx) i
  have inj : Set.InjOn (Behrend.map (2*u)) (H : Set (Fin k → ℕ)) :=
    by
      apply Behrend.map_injOn.mono
      intro x hx i
      exact (digit x hx i).trans_le (by omega)
  refine ⟨s,hs,best,?_,?_,?_,card_image_of_injOn inj⟩
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    exact radix_bound (fun i => (digit x hx i).trans_le (by omega))
  · rw [coe_image]
    apply ThreeAPFree.image' _ _ (layer_free k u s)
    apply Behrend.map_injOn.mono
    rw [Set.add_subset_iff]
    intro x hx y hy i
    change x i + y i < 2*u
    exact digits_no_carry hx hy i
  · rw [card_image_of_injOn inj]
    exact_mod_cast (div_le_iff₀ (by positivity : (0:ℝ) < ↑(k*u^2 : ℕ))).mp h

-- S is zero-based. The actual differences on the lines are d+1.
theorem sphere_set (hu : 0 < u) (hk : 0 < k) :
    ∃ S : Finset ℕ, (∀ d ∈ S, d < (2*u)^k) ∧ ThreeAPFree (S : Set ℕ) ∧
      u^k ≤ S.card * (k*u^2) := by
  obtain ⟨j,_,_,b,f,c,_⟩ := encoded_layer hu hk
  exact ⟨_,b,f,c⟩

def sieveAt {s : ℕ} (i j l : Fin K → Fin s) : Tri (Fin K) s s s where
  left a x z := endpoint (i a) x * endpoint (j a) z
  right b z y := endpoint (j b) z * endpoint (l b) y
  out c x y := endpoint (i c) x * endpoint (l c) y

theorem sieveAt_entry {s : ℕ} (i j l : Fin K → Fin s) (a b c : Fin K) :
    (sieveAt i j l).value a b c =
    if i a = i c ∧ j a = j b ∧ l b = l c then 1 else 0 := by
  unfold Tri.value
  rw [sum_eq_single (i a), sum_eq_single (l b), sum_eq_single (j a)]
  · by_cases hi : i a = i c <;> by_cases hj : j a = j b <;> by_cases hl : l b = l c <;>
      simp_all [sieveAt,endpoint,eq_comm]
  · intro z _ hz; simp [sieveAt,endpoint, Ne.symm hz]
  · simp
  · intro y _ hy; simp [sieveAt,endpoint, Ne.symm hy]
  · simp
  · intro x _ hx; simp [sieveAt,endpoint, Ne.symm hx]
  · simp

-- The interface of the original 3*M construction is a special case.
def sieve (i j l : Fin K → Fin (3*M)) : Tri (Fin K) (3*M) (3*M) (3*M) where
  left a x z := endpoint (i a) x * endpoint (j a) z
  right b z y := endpoint (j b) z * endpoint (l b) y
  out c x y := endpoint (i c) x * endpoint (l c) y

theorem sieve_entry (i j l : Fin K → Fin (3*M)) (a b c : Fin K) :
    (sieve i j l).value a b c =
    if i a = i c ∧ j a = j b ∧ l b = l c then 1 else 0 := by
  exact sieveAt_entry i j l a b c

theorem sieve_specialization (i j l : Fin K → Fin (3*M)) :
    sieve i j l = sieveAt i j l := rfl

/-! One-based differences, with zero-based starting labels. -/
variable {s : ℕ} {E : Finset ℕ}

def passes (E : Finset ℕ) (i j l : Fin s) : Prop :=
  (∃ x ∈ E, j.val = i.val + x) ∧ (∃ y ∈ E, l.val = j.val + y) ∧
    (∃ z ∈ E, l.val = i.val + 2*z)

theorem passes_iff (h : ThreeAPFree (E : Set ℕ)) (i j l : Fin s) :
    passes E i j l ↔ ∃ z ∈ E, j.val = i.val+z ∧ l.val = j.val+z := by
  constructor
  · rintro ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩,⟨z,hz,ez⟩⟩
    have := h hx hz hy (show x+y = z+z by omega)
    exact ⟨z,hz,by omega,by omega⟩
  · rintro ⟨z,hz,a,b⟩
    exact ⟨⟨z,hz,a⟩,⟨z,hz,b⟩,⟨z,hz,by omega⟩⟩

abbrev Survives (s : ℕ) (E : Finset ℕ) :=
  {w : Fin s × Fin s × Fin s // passes E w.1 w.2.1 w.2.2}

theorem recover_pair (h : ThreeAPFree (E : Set ℕ)) (p q : Survives s E) :
    (p.val.1 = q.val.1 ∧ p.val.2.1 = q.val.2.1 ∨
     p.val.2.1 = q.val.2.1 ∧ p.val.2.2 = q.val.2.2 ∨
     p.val.1 = q.val.1 ∧ p.val.2.2 = q.val.2.2) → p = q := by
  obtain ⟨x,_,a,b⟩ := (passes_iff h ..).mp p.property
  obtain ⟨y,_,c,d⟩ := (passes_iff h ..).mp q.property
  intro e
  exact Subtype.ext (Prod.ext (Fin.ext (by omega))
    (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))

def firstSurvivors (s : ℕ) (E : Finset ℕ) (b : ∀ d ∈ E, 1 ≤ d ∧ d ≤ s/3) :
    Fin (s/3) × E ↪ Survives s E where
  toFun t := by
    let x := t.1.val
    let d := t.2.val
    have hx : x < s/3 := t.1.isLt
    have hd : d ≤ s/3 := (b _ t.2.property).2
    exact ⟨(⟨x,by omega⟩,⟨x+d,by omega⟩,⟨x+2*d,by omega⟩),
      ⟨d,t.2.property,rfl⟩,⟨d,t.2.property,by dsimp; omega⟩,⟨d,t.2.property,rfl⟩⟩
  inj' := by
    rintro ⟨i,d⟩ ⟨j,e⟩ eq
    have f : i.val = j.val := congrArg (fun t : Survives s E => t.val.1.val) eq
    have g : i.val + d.val = j.val + e.val :=
      congrArg (fun t : Survives s E => t.val.2.1.val) eq
    exact Prod.ext (Fin.ext f) (Subtype.ext (show d.val = e.val by omega))

theorem sieve_count (b : ∀ d ∈ E, 1 ≤ d ∧ d ≤ s/3) :
    s/3 * E.card ≤ Nat.card (Survives s E) := by
  simpa using Nat.card_le_card_of_injective _ (firstSurvivors s E b).injective

theorem sieve_truncate (h : ThreeAPFree (E : Set ℕ)) (f : Fin K ↪ Survives s E) :
    ∃ t : Tri (Fin K) s s s, ExactBlock t := by
  let i := fun a => (f a).val.1
  let j := fun a => (f a).val.2.1
  let l := fun a => (f a).val.2.2
  refine ⟨sieveAt i j l,?_⟩
  intro a b c
  rw [sieveAt_entry]
  have e : i a = i c ∧ j a = j b ∧ l b = l c ↔ a = c ∧ b = c := by
    constructor
    · rintro ⟨r,t,u⟩
      have ok : passes E (i a) (j a) (l b) :=
        ⟨(f a).property.1,by rw [t]; exact (f b).property.2.1,
          by rw [r,u]; exact (f c).property.2.2⟩
      let w : Survives s E := ⟨(i a,j a,l b),ok⟩
      have x := recover_pair h w (f a) (Or.inl ⟨rfl,rfl⟩)
      have y := recover_pair h w (f b) (Or.inr (Or.inl ⟨t,rfl⟩))
      have z := recover_pair h w (f c) (Or.inr (Or.inr ⟨r,u⟩))
      exact ⟨f.injective (x.symm.trans z), f.injective (y.symm.trans z)⟩
    · rintro ⟨rfl,rfl⟩; simp
  simp only [e]

theorem sieve_any_width (b : ∀ d ∈ E, 1 ≤ d ∧ d ≤ s/3) (h : ThreeAPFree (E : Set ℕ))
    (hk : K ≤ s/3 * E.card) : ∃ t : Tri (Fin K) s s s, ExactBlock t := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin K) ≤ Fintype.card (Fin (s/3) × E) by simpa using hk)
  exact sieve_truncate h (f.trans (firstSurvivors s E b))

theorem add_one_layer {S : Finset ℕ} (hS : ∀ d ∈ S, d < M) (hAP : ThreeAPFree (S : Set ℕ)) :
    let E := S.image (· + 1)
    E.card = S.card ∧ (∀ d ∈ E, 1 ≤ d ∧ d ≤ M) ∧ ThreeAPFree (E : Set ℕ) := by
  intro E
  refine ⟨card_image_of_injective S (fun _ _ h => Nat.add_right_cancel h),?_,?_⟩
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    have := hS x hx
    omega
  · intro a ha b hb c hc e
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
    have t := hAP hx hy hz (show x+z = y+y by omega)
    exact congrArg (· + 1) t

theorem sieve_block {S : Finset ℕ} (hS : ∀ d ∈ S, d < M) (hAP : ThreeAPFree (S : Set ℕ))
    (hK : K ≤ M*S.card) :
    ∃ t : Tri (Fin K) (3*M) (3*M) (3*M), ExactBlock t := by
  obtain ⟨card,b,h⟩ := add_one_layer hS hAP
  apply sieve_any_width _ h
  · rw [Nat.mul_div_cancel_left _ (by decide),card]
    exact hK
  · rw [Nat.mul_div_cancel_left _ (by decide)]
    exact b
