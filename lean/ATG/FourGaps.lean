import ATG.TwoTests
import ATG.PriceDomains

/-! The two equalities of integral widths, the quantitative cost gap,
and all the zero excesses for an optimal tensor restriction. -/
namespace ATG
noncomputable section

variable {N R Q a b c p q r : ℕ} {ε : ℝ} {noG : Bool}

theorem Four.group_widths (w : Four R a b c p q r) :
    let D₁ := a*(p*r)
    let D₂ := (b*p)*(q*r)
    let D₃ := c*(q*r)
    a*(p*r) = D₁ ∧ (b*q)*(p*r) = D₂ ∧ (b*p)*(q*r) = D₂ ∧ c*(q*r) = D₃ ∧
    R ≤ a*(b*q) ∧ R ≤ (b*p)*c := by
  exact ⟨rfl,by ring,rfl,rfl,w.left.cuts.2.2,w.right.cuts.2.2⟩

theorem Maps4.gap_data (t : Maps4 N a b c p q r)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hn : 1 ≤ N) (hQ : 1 ≤ Q) (he : 0 ≤ ε) (hs : ε < 1)
    (h : Admissible (coeff4 N) (shared4 N) t.output 0 Q ε noG) (P : Layout) :
    let R := retain N 0 ε
    let u := cutExcess R (a*(p*r))
    let v := cutExcess R ((b*p)*(q*r))
    let l := cutExcess R (c*(q*r))
    let C := cost4 (d12 P) (d23 P) (d34 P) (d13 P) (d24 P) (d14 P) a b c p q r
    (0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ l) ∧
    (shortest P - (12:ℝ)*R*saved P)*(u+v+l) ≤ C - routeLength P*ATG.B R ∧
    (P ∈ region R → C = routeLength P*ATG.B R →
      u = 0 ∧ v = 0 ∧ l = 0 ∧ p*r = 1 ∧ q*r = 1 ∧
        a = R ∧ b = R ∧ c = R ∧ p = 1 ∧ q = 1 ∧ r = 1) := by
  intro R u v l C
  obtain ⟨_,_,d₁,d₂,d₃,_,_,t₂,t₃⟩ := t.same_labels hQ he h
  have rp : 0 < R := (omitted he hs hn).1
  have f : Four R a b c p q r :=
    ⟨hb,hp,hq,hr,⟨d₁.1.trans d₁.2,d₂.1.trans d₂.2,d₃.1.trans d₃.2⟩,
      ⟨rp,ha,mul_pos hb hq,mul_pos hp hr,fun _ i j => t₂.trans (capacity_test i j)⟩,
      ⟨rp,mul_pos hb hp,hc,mul_pos hq hr,fun _ i j => t₃.trans (capacity_test i j)⟩⟩
  obtain ⟨x,y,z,i,j,k,m⟩ := savings P
  have bound : (shortest P - (12:ℝ)*R*saved P)*(u+v+l) ≤ C - routeLength P*ATG.B R :=
    f.cost_gap x y z i j k m
  refine ⟨f.nn,bound,?_⟩
  intro small e
  have hsmall : saved P < shortest P/((12:ℝ)*R) := small
  have strict : (12:ℝ)*R*saved P < shortest P := (lt_div_iff₀' (by positivity)).mp hsmall
  obtain ⟨nu,nv,nl⟩ := f.nn
  have sum : u+v+l ≤ 0 := by
    rw [e,sub_self] at bound
    exact nonpos_of_mul_nonpos_right bound (sub_pos.mpr strict)
  change 0 ≤ u at nu
  change 0 ≤ v at nv
  change 0 ≤ l at nl
  have unique := (fourExclusion f x y z i j k m strict).2 e.le
  exact ⟨by linarith,by linarith,by linarith,
    by rw [unique.2.2.2.1,unique.2.2.2.2.2,one_mul],
    by rw [unique.2.2.2.2.1,unique.2.2.2.2.2,one_mul],unique⟩
