import ATG.WirePowers
import ATG.FullCrossing

/-! Main integer conclusions starting with unmerged wire lists and the
original word outputs. The equality of the price sets is pointwise in
every parameter, before any limits or infima are taken. -/
namespace ATG
open Real Filter Topology
open scoped Classical
noncomputable section

variable {d n m b q : ℕ} {a h ε v : ℝ} {noG : Bool}

theorem wire_power_budget (hd : 1 ≤ d) (n : ℕ)
    (t : Fin m → WireTerm ((commonLabel (Fin 3) hd).localPower n)) (hq : 1 ≤ q)
    (he : 0 ≤ ε)
    (ad : Admissible (siteCoeff _).toLinearMap ((commonLabel (Fin 3) hd).power n)
      (∑ i, (t i).output) b q ε noG) :
    retain (d^n) b ε ≤ ∑ i, capacity ((t i).input.widthAt {0,2})
      ((t i).input.widthAt {1,2}) ((t i).input.widthAt {0,1}) := by
  rw [words_three_iff,map_sum] at ad
  simp_rw [fromWords_output] at ad
  exact wire_budget (fun i => fromWords hd n (t i)) hq he ad

theorem wire_power_finite (ha : 0 < a) (hb : a < 1) (hd : 1 ≤ d) (n : ℕ)
    (hm : 1 ≤ m) (hq : 1 ≤ q) (he : 0 ≤ ε) (hs : ε < 1) (noG : Bool) (h : ℝ) :
    let K := block (retain (d^n) b ε) m
    let L := block (retain (d^n) 0 ε) m
    let prices := powerMaximum hd n (trianglePlacement ha hb h) noG m b q ε
    let F := sInf prices
    IsLeast prices F ∧ F ≤ min ((1+2*delta a h)*B L) (Delta a h*(B L+18*√(B L))) ∧
    (1 ≤ retain (d^n) b ε →
      Delta a h * B K ≤ F ∧
      (0 < delta a h → delta a h ≤ mu a/20 →
        Delta a h * B K + delta a h*min (B K) (bits (mu a/(20*delta a h))) ≤ F) ∧
      (K = L → delta a h ≤ mu a/(20*K) → F = (1+2*delta a h)*B K)) := by
  rw [power_three]
  have hn := Nat.one_le_pow n d hd
  exact ⟨F3_min ha hb hn hm he hs h,F3_upper ha hb hn hm he hs h noG,
    fun hr => F3_finite ha hb hn hm hq he hs hr h noG⟩

theorem wire_limits (ha : 0 < a) (hb : a < 1) (hd : 2 ≤ d) (hq : 1 ≤ q) (noG : Bool) :
    let F := fun n h => sInf (powerMaximum (show 1 ≤ d by omega) n
      (trianglePlacement ha hb h) noG 1 0 q 0)
    (∀ h : ℝ, h ≠ 0 → Tendsto (fun n => J a d F n h) atTop (𝓝 1)) ∧
    (∀ n : ℕ, 0 < n → F n 0 = B (d^n) ∧ ∀ᶠ h in 𝓝[≠] 0, J a d F n h = 2) ∧
    Tendsto (fun h => limUnder atTop (fun n => J a d F n h)) (𝓝[≠] (0:ℝ)) (𝓝 1) ∧
    Tendsto (fun n => limUnder (𝓝[≠] (0:ℝ)) (J a d F n)) atTop (𝓝 2) := by
  simp only [power_three]
  exact F3_limits ha hb hd hq noG

theorem wire_power_Q (hd : 1 ≤ d) (n : ℕ) (P : Fin 4 ↪ Plane) (hq : 1 ≤ q)
    (he : 0 ≤ ε) (hs : ε < 1) (noG : Bool) (small : layoutOf P ∈ region (retain (d^n) 0 ε)) :
    let R := retain (d^n) 0 ε
    IsLeast (powerSingle hd n P noG q ε) (routeLength (layoutOf P)*B R) ∧
    ∀ L : WireTerm ((commonLabel (Fin 4) hd).localPower n),
      Admissible (siteCoeff _).toLinearMap ((commonLabel (Fin 4) hd).power n)
        L.output 0 q ε noG →
      (L.cost P = routeLength (layoutOf P)*B R ↔
        L.input.widthAt {0,1} = R ∧ L.input.widthAt {1,2} = R ∧ L.input.widthAt {2,3} = R ∧
        L.input.widthAt {0,2} = 1 ∧ L.input.widthAt {1,3} = 1 ∧ L.input.widthAt {0,3} = 1) := by
  intro R
  rw [power_four,← wire_domain_four]
  have q' := wire_Q P (Nat.one_le_pow _ _ hd) hq he hs noG small
  refine ⟨q'.1,?_⟩
  intro L ad
  rw [words_four_iff,fromWords_output] at ad
  exact q'.2 _ ad

def crossingPlacement (v u : ℝ) : Fin 4 ↪ Plane where
  toFun := ![(0,0),(1,u),(2,v),(3,0)]
  inj' := by
    intro i j e
    have t := congrArg Prod.fst e
    fin_cases i <;> fin_cases j <;> norm_num at t
    all_goals rfl

theorem wire_crossing (hd : 1 ≤ d) (n : ℕ) (hq : 1 ≤ q) (he : 0 ≤ ε) (hs : ε < 1)
    (hr : 2 ≤ retain (d^n) 0 ε) (hv : 0 < v) (vs : v ≤ 1/(6*√(retain (d^n) 0 ε))) (noG : Bool) :
    CrossingAt v (fun u => sInf (powerSingle hd n (crossingPlacement v u) noG q ε))
      (retain (d^n) 0 ε) := by
  simp only [power_four]
  exact F4_full_crossing (Nat.one_le_pow _ _ hd) hq he hs hr hv vs noG

