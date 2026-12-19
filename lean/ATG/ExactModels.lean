import ATG.GridWitness
import ATG.Results
import ATG.Comparison
import ATG.Identities

namespace ATG
open Finset Real
noncomputable section

variable {N m b q k x y z : ℕ} {a h ε : ℝ} {noG : Bool}

theorem triangle_distinct (ha : 0 < a) (hb : a < 1) (h : ℝ) :
    (triple 1 a h).ncard = 3 := by
  rw [Set.ncard_eq_three]
  exact ⟨(a,h),(0,0),(1,0),fun e => ha.ne' (congrArg Prod.fst e),
    fun e => hb.ne (congrArg Prod.fst e),fun e =>
      (zero_ne_one : (0:ℝ) ≠ 1) (congrArg Prod.fst e),rfl⟩

theorem coordinate_counts (N : ℕ) :
    Fintype.card (Cube N) = N^3 ∧ Fintype.card (Hyper N) = N^4 := by
  simp [Cube,Hyper]; constructor <;> ring

theorem feasible_nonempty (hn : 0 < N) (hq : 1 ≤ q) (he : 0 ≤ ε) (hs : ε < 1)
    (t : Fin k → Term N)
    (adm : Admissible (coeff3 N) (shared3 N) (∑ i, (t i).maps.output) b q ε noG) :
    0 < k ∧ (∑ i, (t i).maps.output) ≠ 0 := by
  have raw := (meets_iff he).mp ((admissible_three he _).mp adm)
  obtain ⟨_,_,_,_,hg,hd,_,hl⟩ := raw
  have ne := output_nonzero hn hq hs hg hd hl
  have h : (∑ i, (t i).maps.output) ≠ 0 := by
    intro e; rw [e,map_zero] at ne; exact ne rfl
  refine ⟨?_,h⟩
  by_contra! hk
  obtain rfl := Nat.eq_zero_of_le_zero hk
  exact h (by simp)

theorem Maps3.exact_iff (t : Maps3 N x y z) : t.output = shared3 N ↔ ExactBlock t.rows := by
  constructor
  · intro e i j k
    have w := congrFun t.coeff (i,j,k)
    rw [e,shared3_coeff] at w
    simpa [Tri.array,diagonal3,diag3] using w.symm
  · intro h
    apply coeff3_inj
    rw [Maps3.coeff]
    funext p
    obtain ⟨i,j,k⟩ := p
    simp [shared3_coeff,Tri.array,diagonal3,diag3,h i j k]

theorem Tri.exact_iff (t : Tri (Fin N) x y z) : t.maps.output = shared3 N ↔ ExactBlock t := by
  rw [Maps3.exact_iff,t.maps_rows]

theorem sieve_tensor {s K : ℕ} {E : Finset ℕ} (b : ∀ d ∈ E, 1 ≤ d ∧ d ≤ s/3)
    (h : ThreeAPFree (E : Set ℕ)) (hk : K ≤ s/3 * E.card) :
    ∃ t : Maps3 K s s s, t.output = shared3 K := by
  obtain ⟨t,ht⟩ := sieve_any_width b h hk
  exact ⟨t.maps,t.exact_iff.mpr ht⟩

theorem tree_tensor (K : ℕ) (a h : ℝ) :
    (tree K).maps.output = shared3 K ∧
    cost3 a h K K 1 = (side a h + side (1-a) h)*B K ∧
    cost3 a h K K 1 = (1+2*delta a h)*B K := by
  refine ⟨(tree K).exact_iff.mpr (exact_tree K),?_,?_⟩ <;>
    simp only [cost3,B_one,delta] <;> ring

theorem square_cut_cost (a h : ℝ) (z : ℕ) :
    z*z = z^2 ∧ cost3 a h z z z = Delta a h * B (z^2) := by
  refine ⟨by rw [pow_two],?_⟩
  by_cases hz : z = 0
  · simp [hz,cost3,B,bits]
  · rw [B_pow]
    unfold cost3 Delta delta
    push_cast
    ring

theorem retain_of_equal_blocks (hn : 1 ≤ N) (hm : 1 ≤ m) (he : 0 ≤ ε) (hs : ε < 1)
    (eq : block (retain N b ε) m = block (retain N 0 ε) m) :
    1 ≤ retain N b ε := by
  have hp := (block_cover (omitted he hs hn).1 hm).1
  rw [← eq] at hp
  by_contra! t
  have h₀ : retain N b ε = 0 := by omega
  simp [h₀,block] at hp

theorem F3_equal_blocks (ha : 0 < a) (hb : a < 1)
    (hn : 1 ≤ N) (hm : 1 ≤ m) (hq : 1 ≤ q) (he : 0 ≤ ε) (hs : ε < 1)
    (eq : block (retain N b ε) m = block (retain N 0 ε) m) (h : ℝ) (noG : Bool) :
    let K := block (retain N b ε) m
    (delta a h ≤ mu a/(20*K) ∨ h^2 ≤ a*(1-a)*mu a/(5*K)) →
    F3 a noG N m b q ε h = (1+2*delta a h)*B K := by
  have hr := retain_of_equal_blocks hn hm he hs eq
  intro K small
  rcases small with s|s
  · exact (F3_finite ha hb hn hm hq he hs hr h noG).2.2 eq s
  · rw [F3_eq ha hb hn hm he hs]
    exact triangle_height ha hb hn hm hq he hs hr h noG eq s

theorem F3_height (ha : 0 < a) (hb : a < 1)
    (hn : 1 ≤ N) (hm : 1 ≤ m) (hq : 1 ≤ q) (he : 0 ≤ ε) (hs : ε < 1)
    (h₀ : b = 0 ∨ ε = 0) (h : ℝ) (noG : Bool) :
    let K := block (retain N 0 ε) m
    (delta a h ≤ mu a/(20*K) ∨ h^2 ≤ a*(1-a)*mu a/(5*K)) →
    F3 a noG N m b q ε h = (1+2*delta a h)*B K := by
  have eq := blocks_equal N m h₀
  simpa only [eq] using F3_equal_blocks ha hb hn hm hq he hs eq h noG
