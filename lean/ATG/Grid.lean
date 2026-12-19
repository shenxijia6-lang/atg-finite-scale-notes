import ATG.Reduction
import ATG.Trees

namespace ATG
open Finset
noncomputable section

/-! The grid is imposed on the total array Z. The flag noG optionally
requires the congruence error to vanish. -/
variable {J : Type} [Fintype J] {N b q : ℕ} {ε : ℝ} {noG : Bool}
  {Y : J → ℤ} {Z : J → ℂ}

def Meets (N b q : ℕ) (ε : ℝ) (noG : Bool) (Y : J → ℤ) (Z : J → ℂ) : Prop :=
  ∃ U G L : J → ℤ,
    (∀ i, (2:ℂ)^b * Z i = (U i : ℂ)) ∧
    (∀ i, 2^b * Y i = U i + 2^b * G i + L i) ∧
    (∀ i, 2^q ∣ G i) ∧ (noG = true → G = 0) ∧
    ∑ i, (L i : ℝ)^2 ≤ (2:ℝ)^(2*b)*ε^2*N

theorem meets_iff (he : 0 ≤ ε) :
    Meets N b q ε noG Y Z ↔
      ∃ U G : J → ℤ, ∃ L : J → ℂ,
        (∀ i, Z i = (U i : ℂ) / 2^b) ∧
        (∀ i, (Y i : ℂ) = Z i + (G i : ℂ) + L i) ∧
        (∀ i, 2^q ∣ G i) ∧ (noG = true → G = 0) ∧
        Real.sqrt (∑ i, ‖L i‖^2) ≤ ε * Real.sqrt N := by
  have nz : (2:ℂ)^b ≠ 0 := pow_ne_zero _ (by norm_num)
  have scale (L : J → ℂ) (l : J → ℤ) (hl : ∀ i, (2:ℂ)^b * L i = l i) :
      Real.sqrt (∑ i, ‖L i‖^2) ≤ ε * Real.sqrt N ↔
      ∑ i, (l i : ℝ)^2 ≤ (2:ℝ)^(2*b)*ε^2*N := by
    have e : ∑ i, (l i : ℝ)^2 = (2:ℝ)^(2*b) * ∑ i, ‖L i‖^2 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      have t := congrArg (fun z : ℂ => ‖z‖^2) (hl i)
      simpa [norm_mul, norm_pow, mul_pow, ← pow_mul, Nat.mul_comm b 2,
        Complex.norm_intCast, sq_abs] using t.symm
    rw [Real.sqrt_le_iff, and_iff_right (by positivity), mul_pow, Real.sq_sqrt (by positivity),
      e, mul_assoc ((2:ℝ)^(2*b)), mul_le_mul_iff_right₀ (by positivity)]
  constructor
  · rintro ⟨U,G,l,hu,hg,hd,h0,hl⟩
    let L := fun i => (l i : ℂ)/2^b
    have e (i) : (2:ℂ)^b * L i = l i := mul_div_cancel₀ _ nz
    refine ⟨U,G,L,fun i => (eq_div_iff nz).mpr ((mul_comm ..).trans (hu i)),
      ?_,hd,h0,(scale L l e).mpr hl⟩
    intro i
    apply mul_left_cancel₀ nz
    rw [mul_add, mul_add, hu i, e i]
    exact_mod_cast hg i
  · rintro ⟨U,G,L,hu,hg,hd,h0,hl⟩
    let l := fun i => (2:ℤ)^b * Y i - (U i + 2^b * G i)
    have u (i) : (2:ℂ)^b * Z i = U i := by rw [hu i, mul_div_cancel₀ _ nz]
    have e (i) : (2:ℂ)^b * L i = l i := by
      unfold l
      push_cast
      rw [hg, mul_add, mul_add, u]
      ring
    exact ⟨U,G,l,u,fun i => (add_sub_cancel _ _).symm,hd,h0,(scale L l e).mp hl⟩

theorem Meets.restrict (h : Meets N b q ε noG Y Z) (hq : 1 ≤ q) (first : J → Fin N) :
    ∃ f : Fin (retain N b ε) ↪ Fin N, ∀ i, first i ∈ Set.range f →
      ∃ t : ℤ, (t : ℂ) = Z i ∧ t ≡ Y i [ZMOD 2] := by
  obtain ⟨U,G,L,hu,hg,hd,_,hl⟩ := h
  obtain ⟨S,hs,ht⟩ := project first Y U G L hq hg hd hl
  let e := (equivFinOfCardEq hs).symm
  let f : Fin (retain N b ε) ↪ Fin N :=
    e.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))
  refine ⟨f,fun i hi => ?_⟩
  have m : first i ∈ S := by
    obtain ⟨a,ha⟩ := hi
    rw [← ha]
    exact (e a).property
  obtain ⟨_,t,eq,hmod⟩ := ht i m
  refine ⟨t,?_,hmod⟩
  apply mul_left_cancel₀ (show (2:ℂ)^b ≠ 0 from pow_ne_zero _ (by norm_num))
  rw [hu,eq]
  push_cast
  rfl

abbrev Cube (N : ℕ) := Fin N × Fin N × Fin N
def Tri.array {N x y z : ℕ} (t : Tri (Fin N) x y z) (p : Cube N) := t.value p.1 p.2.1 p.2.2
def diagonal3 (N : ℕ) (p : Cube N) := diag3 p.1 p.2.1 p.2.2

theorem projected_budget {m : ℕ} {x y z : Fin m → ℕ}
    (t : ∀ i, Tri (Fin N) (x i) (y i) (z i)) (hq : 1 ≤ q)
    (h : Meets N b q ε noG (diagonal3 N)
      (fun p => ∑ i, (t i).value p.1 p.2.1 p.2.2)) :
    retain N b ε ≤ ∑ i, capacity (x i) (y i) (z i) := by
  obtain ⟨f,hf⟩ := h.restrict hq Prod.fst
  choose T ht hmod using fun a b c => hf (f a,f b,f c) ⟨a,rfl⟩
  have d : ModDiag T := by
    intro a b c
    simpa [diagonal3,diag3, f.injective.eq_iff] using hmod a b c
  have w := capacity_budget (fun i => (t i).restrict f) d ht
  simpa using w
