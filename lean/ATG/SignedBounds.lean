import ATG.WireOutcomes
import ATG.DomainChecks

/-! The two ceilings in §4 are integer ceilings. This formulation makes
the domain of (3) explicit and needs only equality of the signed block
counts in (4). It starts before parallel wires are put in any order. -/
namespace ATG
open Real
noncomputable section

variable {d N m b q : ℕ} {a ε : ℝ}

def signedK (N b m : ℕ) (ε : ℝ) : ℤ := ⌈(signedRetain N b ε : ℝ) / m⌉

theorem signedK_pos_iff (hm : 1 ≤ m) :
    0 < signedK N b m ε ↔ 1 ≤ signedRetain N b ε := by
  rw [signedK, Int.ceil_pos, div_pos_iff_of_pos_right (by positivity : (0:ℝ) < m),
    Int.cast_pos]
  omega

theorem signedK_upper (hn : 1 ≤ N) (hm : 1 ≤ m) (he : 0 ≤ ε) (hs : ε < 1) :
    0 < signedK N 0 m ε ∧ signedK N 0 m ε = (block (retain N 0 ε) m : ℤ) := by
  have p := (retain_signed N 0 ε).2.1.mp (omitted he hs hn).1
  exact ⟨(signedK_pos_iff hm).mpr p,(signed_block hm p).symm⟩

theorem signedK_equal_iff (hn : 1 ≤ N) (hm : 1 ≤ m) (he : 0 ≤ ε) (hs : ε < 1) :
    signedK N b m ε = signedK N 0 m ε ↔
      block (retain N b ε) m = block (retain N 0 ε) m := by
  obtain ⟨pos,up⟩ := signedK_upper hn hm he hs
  constructor
  · intro e
    have p := (signedK_pos_iff hm).mp (e.symm ▸ pos : 0 < signedK N b m ε)
    exact Int.ofNat_injective ((signed_block hm p).trans (e.trans up))
  · intro e
    have p := (retain_signed N b ε).2.1.mp (retain_of_equal_blocks hn hm he hs e)
    exact (signed_block hm p).symm.trans ((congrArg Nat.cast e).trans up.symm)

theorem signedK_equal (hn : 1 ≤ N) (hm : 1 ≤ m) (he : 0 ≤ ε) (hs : ε < 1)
    (hcase : b = 0 ∨ ε = 0) :
    signedK N b m ε = signedK N 0 m ε :=
  (signedK_equal_iff hn hm he hs).mpr (blocks_equal N m hcase)

/-- (U), (6a), (3), (4) and the height criterion, in the same feasible
set. In particular (U) has no test on the signed lower count. -/
theorem signed_finite (ha : 0 < a) (hb : a < 1) (hn : 1 ≤ N) (hm : 1 ≤ m)
    (hq : 1 ≤ q) (he : 0 ≤ ε) (hs : ε < 1) (noG : Bool) (h : ℝ) :
    let P := wireMaximum (trianglePlacement ha hb h) noG N m b q ε
    let F := sInf P
    let L := signedK N 0 m ε
    let K := signedK N b m ε
    IsLeast P F ∧ 1 ≤ L ∧
    F ≤ min ((1+2*delta a h)*bits L) (Delta a h*(bits L+18*√(bits L))) ∧
    (1 ≤ signedRetain N b ε →
      1 ≤ K ∧ Delta a h * bits K ≤ F ∧
      (delta a h = 0 → bits K ≤ F) ∧
      (0 < delta a h → delta a h ≤ mu a/20 →
        Delta a h * bits K + delta a h*min (bits K) (bits (mu a/(20*delta a h))) ≤ F)) ∧
    (K = L → 1 ≤ signedRetain N b ε ∧
      ((delta a h ≤ mu a/(20*K) ∨ h^2 ≤ a*(1-a)*mu a/(5*K)) →
       F = (1+2*delta a h)*bits K)) := by
  rw [wire_domain_three]
  dsimp only
  obtain ⟨pos,up⟩ := signedK_upper hn hm he hs
  refine ⟨F3_min ha hb hn hm he hs h,by omega,?_,?_,?_⟩
  · rw [up,Int.cast_natCast]
    exact F3_upper ha hb hn hm he hs h noG
  · intro hr
    have p := (signedK_pos_iff hm).mpr hr
    refine ⟨by omega,?_⟩
    rw [show signedK N b m ε = _ from (signed_block hm hr).symm,Int.cast_natCast]
    have l := F3_finite ha hb hn hm hq he hs ((retain_signed N b ε).2.1.mpr hr) h noG
    exact ⟨l.1,fun hz => by simpa only [Delta,hz,add_zero,one_mul,B,F3] using l.1,l.2.1⟩
  · intro e
    have p := (signedK_pos_iff hm).mp (e.symm ▸ pos : 0 < signedK N b m ε)
    refine ⟨p,?_⟩
    rw [show signedK N b m ε = _ from (signed_block hm p).symm,Int.cast_natCast]
    exact F3_equal_blocks ha hb hn hm hq he hs ((signedK_equal_iff hn hm he hs).mp e) h noG

/-- (5) with the manuscript's signed R₋ on the left. -/
theorem signed_wire_budget (hd : 1 ≤ d) (n : ℕ)
    (t : Fin m → WireTerm ((commonLabel (Fin 3) hd).localPower n)) (hq : 1 ≤ q)
    (he : 0 ≤ ε) {noG : Bool}
    (ad : Admissible (siteCoeff _).toLinearMap ((commonLabel (Fin 3) hd).power n)
      (∑ i, (t i).output) b q ε noG) :
    ⌈(1-(2:ℝ)^(2*b)*ε^2)*(d^n:ℕ)⌉ ≤
      (↑(∑ i, capacity ((t i).input.widthAt {0,2}) ((t i).input.widthAt {1,2})
        ((t i).input.widthAt {0,1})) : ℤ) := by
  apply (le_max_right (0:ℤ) (signedRetain (d^n) b ε)).trans
  rw [← (retain_signed (d^n) b ε).1]
  exact Int.ofNat_le.mpr (wire_power_budget hd n t hq he ad)

