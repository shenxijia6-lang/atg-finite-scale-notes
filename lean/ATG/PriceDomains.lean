import ATG.Parallel
import ATG.FullCrossing
import ATG.ExactModels

/-! Unmerged parallel wires and exact restrictions give the same price
sets as their specializations in the main statements. -/
namespace ATG
open Finset Real
noncomputable section

variable {N m b q : ℕ} {a h ε : ℝ} {noG : Bool}

theorem lines_of_width (n : ℕ) (hn : 0 < n) : ∃ L : Lines, L.total = n :=
  ⟨⟨1,fun _ => n,fun _ => hn⟩,by simp [Lines.total]⟩

theorem Lines.ignored (L : Lines) : L.total = 1 ↔ ∀ i, L.width i = 1 := by
  constructor
  · intro e i
    have u : L.width i ∣ L.total := dvd_prod_of_mem L.width (mem_univ i)
    rw [e] at u
    exact Nat.eq_one_of_dvd_one u
  · intro e
    exact prod_eq_one fun i _ => e i

structure ParallelTerm (N : ℕ) where
  X : Lines
  Y : Lines
  Z : Lines
  maps : Parallel3 N X Y Z

def ParallelTerm.cost (t : ParallelTerm N) (a h : ℝ) :=
  t.X.price (side a h) + t.Y.price (side (1-a) h) + t.Z.price 1

def ParallelTerm.group (t : ParallelTerm N) : Term N :=
  ⟨t.X.total,t.Y.total,t.Z.total,⟨t.X.positive,t.Y.positive,t.Z.positive⟩,t.maps.group⟩

theorem ParallelTerm.collapse (t : ParallelTerm N) (a h : ℝ) :
    t.group.maps.output = t.maps.output ∧ t.group.cost a h = t.cost a h :=
  ⟨t.maps.group_output,(parallel_price3 _ _ _ _ _).symm⟩

theorem Term.expand (t : Term N) :
    ∃ s : ParallelTerm N, s.maps.output = t.maps.output ∧ ∀ a h, s.cost a h = t.cost a h := by
  obtain ⟨x,y,z,⟨hx,hy,hz⟩,t⟩ := t
  obtain ⟨X,rfl⟩ := lines_of_width x hx
  obtain ⟨Y,rfl⟩ := lines_of_width y hy
  obtain ⟨Z,rfl⟩ := lines_of_width z hz
  obtain ⟨s,e⟩ := Parallel3.expand t
  exact ⟨⟨X,Y,Z,s⟩,e,fun a h => parallel_price3 X Y Z a h⟩

def parallelPrices3 (a : ℝ) (noG : Bool) : Prices := fun N m b q ε h C =>
  ∃ k, k ≤ m ∧ ∃ t : Fin k → ParallelTerm N,
    Admissible (coeff3 N) (shared3 N) (∑ i, (t i).maps.output) b q ε noG ∧
    IsGreatest (Set.range (fun i => (t i).cost a h)) C

theorem parallel_domain3 (a : ℝ) (noG : Bool) : parallelPrices3 a noG = actualPrices a noG := by
  funext N m b q ε h
  ext C
  constructor
  · rintro ⟨k,hk,t,adm,price⟩
    refine ⟨k,hk,fun i => (t i).group,?_,?_⟩
    · simpa only [fun i => ((t i).collapse a h).1] using adm
    · simpa only [fun i => ((t i).collapse a h).2] using price
  · rintro ⟨k,hk,t,adm,price⟩
    choose s e f using fun i => (t i).expand
    refine ⟨k,hk,s,?_,?_⟩
    · simpa only [e] using adm
    · simpa only [f] using price

def exactPrices3 (a h : ℝ) (N m : ℕ) : Set ℝ :=
  {C | ∃ k, k ≤ m ∧ ∃ t : Fin k → Term N, (∑ i, (t i).maps.output) = shared3 N ∧
    IsGreatest (Set.range (fun i => (t i).cost a h)) C}

theorem exact_domain3 (a h : ℝ) (N m b q : ℕ) :
    actualPrices a true N m b q 0 h = exactPrices3 a h N m := by
  ext C
  constructor
  · rintro ⟨k,hk,t,p,w⟩; exact ⟨k,hk,t,(exact_three _).mp p,w⟩
  · rintro ⟨k,hk,t,p,w⟩; exact ⟨k,hk,t,(exact_three _).mpr p,w⟩

def parallelPrices4 (p : Layout) (noG : Bool) (N q : ℕ) (ε : ℝ) : Set ℝ :=
  {C | ∃ L M D X Y Z : Lines, ∃ t : Parallel4 N L M D X Y Z,
    Admissible (coeff4 N) (shared4 N) t.output 0 q ε noG ∧
    L.price (d12 p) + M.price (d23 p) + D.price (d34 p) + X.price (d13 p) +
      Y.price (d24 p) + Z.price (d14 p) = C}

theorem parallel_domain4 (p : Layout) (noG : Bool) (N q : ℕ) (ε : ℝ) :
    parallelPrices4 p noG N q ε = layoutPrices p noG N q ε := by
  ext C
  constructor
  · rintro ⟨L,M,D,X,Y,Z,t,adm,price⟩
    refine ⟨_,_,_,_,_,_,t.group,L.positive,M.positive,D.positive,X.positive,Y.positive,
      Z.positive,?_,?_⟩
    · rwa [t.group_output]
    · exact (parallel_price4 _ _ _ _ _ _ _ _ _ _ _ _).symm.trans price
  · rintro ⟨i,j,k,x,y,z,t,hi,hj,hk,hx,hy,hz,adm,price⟩
    obtain ⟨L,rfl⟩ := lines_of_width i hi
    obtain ⟨M,rfl⟩ := lines_of_width j hj
    obtain ⟨D,rfl⟩ := lines_of_width k hk
    obtain ⟨X,rfl⟩ := lines_of_width x hx
    obtain ⟨Y,rfl⟩ := lines_of_width y hy
    obtain ⟨Z,rfl⟩ := lines_of_width z hz
    obtain ⟨s,e⟩ := Parallel4.expand t
    exact ⟨L,M,D,X,Y,Z,s,e.symm ▸ adm,(parallel_price4 _ _ _ _ _ _ _ _ _ _ _ _).trans price⟩

def exactPrices4 (p : Layout) (N : ℕ) : Set ℝ :=
  {C | ∃ i j k x y z : ℕ, ∃ t : Maps4 N i j k x y z,
    0 < i ∧ 0 < j ∧ 0 < k ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
    t.output = shared4 N ∧ cost4 (d12 p) (d23 p) (d34 p) (d13 p) (d24 p) (d14 p)
      i j k x y z = C}

theorem exact_domain4 (p : Layout) (N q : ℕ) :
    layoutPrices p true N q 0 = exactPrices4 p N := by
  ext C
  simp only [layoutPrices,tensorPrices4,exactPrices4,Set.mem_setOf_eq,exact_four]

theorem Q_parallel (hn : 1 ≤ N) (hq : 1 ≤ q) (he : 0 ≤ ε) (hs : ε < 1) (p : Layout)
    (small : p ∈ region (retain N 0 ε)) (noG : Bool) :
    let R := retain N 0 ε
    IsLeast (parallelPrices4 p noG N q ε) (routeLength p * B R) ∧
    ∀ (L M D X Y Z : Lines) (t : Parallel4 N L M D X Y Z),
      Admissible (coeff4 N) (shared4 N) t.output 0 q ε noG →
      (L.price (d12 p) + M.price (d23 p) + D.price (d34 p) + X.price (d13 p) +
        Y.price (d24 p) + Z.price (d14 p) = routeLength p * B R ↔
        L.total = R ∧ M.total = R ∧ D.total = R ∧
        (∀ i, X.width i = 1) ∧ (∀ i, Y.width i = 1) ∧ (∀ i, Z.width i = 1)) := by
  intro R
  rw [parallel_domain4]
  have min := Q hn hq he hs noG p small
  refine ⟨min,?_⟩
  intro L M D X Y Z t ht
  rw [parallel_price4,← X.ignored,← Y.ignored,← Z.ignored]
  constructor
  · intro cost
    apply Q_unique hn hq he hs p small t.group L.positive M.positive D.positive
      X.positive Y.positive Z.positive (noG := noG)
    · rwa [t.group_output]
    · rw [cost]; exact min
  · rintro ⟨l,m,d,x,y,z⟩
    rw [cost4,l,m,d,x,y,z,B_one,routeLength]
    ring

theorem Q_exact (hn : 1 ≤ N) (p : Layout) (small : p ∈ region N) :
    IsLeast (exactPrices4 p N) (routeLength p * B N) ∧
    ∀ (i j k x y z : ℕ) (t : Maps4 N i j k x y z), 0 < i → 0 < j → 0 < k →
      0 < x → 0 < y → 0 < z → t.output = shared4 N →
      (cost4 (d12 p) (d23 p) (d34 p) (d13 p) (d24 p) (d14 p) i j k x y z =
        routeLength p * B N ↔ i = N ∧ j = N ∧ k = N ∧ x = 1 ∧ y = 1 ∧ z = 1) := by
  have hp : p ∈ region (retain N 0 0) := by rwa [exact_size]
  have min := Q hn (show 1 ≤ 1 by decide) (le_refl 0) zero_lt_one true p hp
  rw [exact_size] at min
  refine ⟨by rwa [← exact_domain4 p N 1],?_⟩
  intro i j k x y z t hi hj hk hx hy hz ht
  constructor
  · intro e
    have w := Q_unique hn (show 1 ≤ 1 by decide) (le_refl 0) zero_lt_one p hp t
      hi hj hk hx hy hz ((exact_four _).mpr ht) (e.symm ▸ min)
    simpa only [exact_size] using w
  · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    rw [cost4,B_one,routeLength]; ring

theorem exact_every_size (hn : 2 ≤ N) :
    ∃ v, CrossingAt v (fun u => sInf (exactPrices4 (moving v u) N)) N := by
  simpa only [F4,exact_domain4] using F4_every_size hn (show 1 ≤ 1 by decide) true

theorem exact_smallest :
    CrossingAt (1/10) (fun u => sInf (exactPrices4 (moving (1/10) u) 2)) 2 := by
  simpa only [F4,exact_domain4] using F4_smallest (show 1 ≤ 1 by decide) true

theorem Q_one (hn : 1 ≤ N) (hq : 1 ≤ q) (he : 0 ≤ ε) (hs : ε < 1)
    (hR : retain N 0 ε = 1) (p : Layout) (small : p ∈ region 1) (noG : Bool) :
    IsLeast (parallelPrices4 p noG N q ε) 0 ∧
    ∀ (L M D X Y Z : Lines) (t : Parallel4 N L M D X Y Z),
      Admissible (coeff4 N) (shared4 N) t.output 0 q ε noG →
      (L.price (d12 p) + M.price (d23 p) + D.price (d34 p) + X.price (d13 p) +
        Y.price (d24 p) + Z.price (d14 p) = 0 ↔
        (∀ i, L.width i = 1) ∧ (∀ i, M.width i = 1) ∧ (∀ i, D.width i = 1) ∧
        (∀ i, X.width i = 1) ∧ (∀ i, Y.width i = 1) ∧ (∀ i, Z.width i = 1)) := by
  simpa only [hR,B_one,mul_zero,Lines.ignored] using
    Q_parallel hn hq he hs p (by rwa [hR]) noG

theorem F4_min (p : Layout) (hn : 1 ≤ N) (he : 0 ≤ ε) (hs : ε < 1)
    (distinct : 0 < d12 p ∧ 0 < d23 p ∧ 0 < d34 p ∧ 0 < d13 p ∧ 0 < d24 p ∧ 0 < d14 p) :
    IsLeast (layoutPrices p noG N q ε) (F4 p noG N q ε) := by
  classical
  let D := layoutPrices p noG N q ε
  let U := routeLength p * B (retain N 0 ε)
  have hu : U ∈ D := by
    unfold D
    rw [layoutPrices,tensor_prices4_eq _ _ _ _ _ _ _ _ _ he]
    exact quad_upper hn he hs
  obtain ⟨a,b,c,x,y,z⟩ := distinct
  obtain ⟨A,ha⟩ := width_bound a U
  obtain ⟨B',hb⟩ := width_bound b U
  obtain ⟨C,hc⟩ := width_bound c U
  obtain ⟨X,hx⟩ := width_bound x U
  obtain ⟨Y,hy⟩ := width_bound y U
  obtain ⟨Z,hz⟩ := width_bound z U
  let prices := (range A ×ˢ range B' ×ˢ range C ×ˢ range X ×ˢ range Y ×ˢ range Z).image
    (fun ⟨i,j,k,l,r,t⟩ => cost4 (d12 p) (d23 p) (d34 p) (d13 p) (d24 p) (d14 p) i j k l r t)
  have bound : ∀ T ∈ D, T ≤ U → T ∈ prices := by
    rintro T ⟨i,j,k,l,r,t,_,hi,hj,hk,hl,hr,ht,_,rfl⟩ h
    have f₁ := mul_nonneg a.le (B_nn hi)
    have f₂ := mul_nonneg b.le (B_nn hj)
    have f₃ := mul_nonneg c.le (B_nn hk)
    have f₄ := mul_nonneg x.le (B_nn hl)
    have f₅ := mul_nonneg y.le (B_nn hr)
    have f₆ := mul_nonneg z.le (B_nn ht)
    unfold cost4 at h
    refine mem_image.mpr ⟨(i,j,k,l,r,t),?_,rfl⟩
    simp only [mem_product,mem_range]
    exact ⟨ha i hi (by linarith),hb j hj (by linarith),hc k hk (by linarith),
      hx l hl (by linarith),hy r hr (by linarith),hz t ht (by linarith)⟩
  let S := prices.filter (· ∈ D)
  have hU : U ∈ S := mem_filter.mpr ⟨bound U hu le_rfl,hu⟩
  obtain ⟨T,hT,w⟩ := exists_min_image S id ⟨U,hU⟩
  have min : IsLeast D T := by
    refine ⟨(mem_filter.mp hT).2,?_⟩
    intro m hm
    rcases le_total m U with u|u
    · exact w m (mem_filter.mpr ⟨bound m hm u,hm⟩)
    · exact (w U hU).trans u
  change IsLeast D (sInf D)
  rwa [min.csInf_eq]
