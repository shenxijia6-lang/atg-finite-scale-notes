import ATG.Positions
import Mathlib.Analysis.Convex.Topology

/-! The fixed edge, its two replacements and the vertices at the crossing. -/
namespace ATG
open Set Real Filter Topology
noncomputable section

variable {u v : ℝ}

theorem exposed_vertex {S : Set Plane} {p : Plane} (hp : p ∈ S)
    (φ : Plane →ₗ[ℝ] ℝ) (hφ : ∀ x ∈ S, x = p ∨ φ x < φ p) :
    p ∈ (convexHull ℝ S).extremePoints ℝ := by
  let T := {x : Plane | x = p ∨ φ x < φ p}
  have le {x : Plane} (hx : x ∈ T) : φ x ≤ φ p := by
    rcases hx with rfl|e
    · exact le_rfl
    · exact e.le
  have strict {x y : Plane} (hx : φ x < φ p) (hy : y ∈ T) {a b : ℝ}
      (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) : φ (a • x + b • y) < φ p := by
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (le hy) hb.le,mul_lt_mul_of_pos_left hx ha,
      congrArg (fun c : ℝ => c * φ p) hab]
  have cv : Convex ℝ T := by
    rw [convex_iff_forall_pos]
    intro x hx y hy a b ha hb hab
    rcases hx with rfl|hx
    · rcases hy with rfl|hy
      · exact Or.inl (Convex.combo_self hab _)
      · right; rw [add_comm]; exact strict hy (Or.inl rfl) hb ha ((add_comm ..).trans hab)
    · exact Or.inr (strict hx hy ha hb hab)
  have sub := convexHull_min (show S ⊆ T from fun x hx => hφ x hx) cv
  rw [mem_extremePoints_iff_left]
  refine ⟨subset_convexHull ℝ _ hp,?_⟩
  rintro x hx y hy ⟨a,b,ha,hb,hab,e⟩
  rcases sub hx with t|t
  · exact t
  · exact ((strict t (sub hy) ha hb hab).ne (congrArg φ e)).elim

theorem fixed_vertices (hv : 0 < v) (hu : u ≤ v/2) :
    triple 3 2 v ⊆ (convexHull ℝ (quadPoints v u)).extremePoints ℝ := by
  intro x hx
  have p : x ∈ quadPoints v u := Or.inr hx
  rcases hx with rfl|rfl|h
  · apply exposed_vertex p (LinearMap.snd ℝ ℝ ℝ)
    simp [quadPoints,triple,base,hv,show u < v by linarith]
  · apply exposed_vertex p (-LinearMap.fst ℝ ℝ ℝ)
    norm_num [quadPoints,triple,base]
  · have e : x = ((3:ℝ),0) := h
    subst x
    apply exposed_vertex p (LinearMap.fst ℝ ℝ ℝ)
    norm_num [quadPoints,triple,base]

theorem fixed_hull_closed (v : ℝ) : IsClosed (convexHull ℝ (triple 3 2 v)) :=
  Set.Finite.isClosed_convexHull ℝ (by simp [triple,base])

theorem strictly_inside (hv : 0 < v) (hp : 0 < u) (hu : u < v/2) :
    ((1:ℝ),u) ∈ interior (convexHull ℝ (triple 3 2 v)) := by
  let U := {p : Plane | 0 < p.2/v} ∩ {p : Plane | 2*(p.2/v) < p.1} ∩
    {p : Plane | p.1+p.2/v < 3}
  have op : IsOpen U := by
    unfold U
    apply IsOpen.inter
    · apply IsOpen.inter <;> apply isOpen_lt <;> fun_prop
    · apply isOpen_lt <;> fun_prop
  have sub : U ⊆ convexHull ℝ (triple 3 2 v) := by
    rintro ⟨x,y⟩ ⟨⟨h₀,h₁⟩,h₂⟩
    let b := y/v
    let c := (x-2*b)/3
    change 0 < b at h₀
    change 2*b < x at h₁
    change x+b < 3 at h₂
    let w : Fin 3 → ℝ := ![1-b-c,b,c]
    let p : Fin 3 → Plane := ![(0,0),(2,v),(3,0)]
    have ww : ∀ i ∈ Finset.univ, 0 ≤ w i := by
      intro i _
      fin_cases i
      · change 0 ≤ 1-b-c; unfold c; linarith
      · exact h₀.le
      · change 0 ≤ c; unfold c; linarith
    have s : ∑ i, w i = 1 := by
      rw [Fin.sum_univ_three]
      change 1-b-c+b+c = 1
      ring
    have z : ∀ i ∈ Finset.univ, p i ∈ convexHull ℝ (triple 3 2 v) := by
      intro i _
      apply subset_convexHull
      fin_cases i <;> norm_num [p,triple,base]
    have e : ∑ i, w i • p i = (x,y) := by
      rw [Fin.sum_univ_three]
      change (1-b-c) • ((0:ℝ),(0:ℝ)) + b • ((2:ℝ),v) + c • ((3:ℝ),0) = _
      ext
      · change (1-b-c)*0+b*2+c*3 = x; unfold c; ring
      · change (1-b-c)*0+b*v+c*0 = y
        simp [b,hv.ne']
    rw [← e]
    exact (convex_convexHull ℝ _).sum_mem ww s z
  have a : u/v < 1/2 := (div_lt_iff₀ hv).mpr (by linarith)
  exact interior_maximal sub op ⟨⟨div_pos hp hv,show 2*(u/v) < 1 by linarith⟩,
    show 1+u/v < 3 by linarith⟩

theorem lower_edge {S : Set Plane} {P Q : Plane} (m b : ℝ)
    (hS : ∀ p ∈ S, m*p.1+b ≤ p.2) (hp : P ∈ S) (hq : Q ∈ S)
    (p₀ : m*P.1+b = P.2) (q₀ : m*Q.1+b = Q.2) :
    segment ℝ P Q ⊆ frontier (convexHull ℝ S) := by
  have sub : convexHull ℝ S ⊆ {p : Plane | m*p.1+b ≤ p.2} := by
    apply convexHull_min (fun p h => hS p h)
    intro x hx y hy r s hr hs e
    change m*x.1+b ≤ x.2 at hx
    change m*y.1+b ≤ y.2 at hy
    change m*(r*x.1+s*y.1)+b ≤ r*x.2+s*y.2
    linarith [mul_le_mul_of_nonneg_left hx hr,mul_le_mul_of_nonneg_left hy hs,
      congrArg (fun t => t*b) e]
  intro p hpq
  have h := (convex_convexHull ℝ S).segment_subset
    (subset_convexHull ℝ S hp) (subset_convexHull ℝ S hq) hpq
  have e : m*p.1+b = p.2 := by
    obtain ⟨r,s,_,_,ers,rfl⟩ := hpq
    change m*(r*P.1+s*Q.1)+b = r*P.2+s*Q.2
    linarith [congrArg (fun t => t*b) ers,congrArg (fun t => r*t) p₀,
      congrArg (fun t => s*t) q₀]
  refine ⟨subset_closure h,?_⟩
  change p ∈ (interior (convexHull ℝ S))ᶜ
  rw [← closure_compl]
  have lim : Tendsto (fun t : ℝ => (p.1,p.2-t)) (𝓝[>] 0) (𝓝 p) := by
    have t : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := p.1)).prodMk_nhds (t.const_sub p.2)
  apply mem_closure_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with t ht
  intro hc
  have l : m*p.1+b ≤ p.2-t := sub hc
  linarith [show 0 < t from ht]

theorem base_boundary (hv : 0 < v) :
    ((1:ℝ),(0:ℝ)) ∈ openSegment ℝ ((0:ℝ),(0:ℝ)) ((3:ℝ),(0:ℝ)) ∧
    segment ℝ ((0:ℝ),(0:ℝ)) ((3:ℝ),(0:ℝ)) ⊆ frontier (convexHull ℝ (triple 3 2 v)) := by
  constructor
  · refine ⟨2/3,1/3,by norm_num,by norm_num,by norm_num,?_⟩
    ext <;> norm_num
  · apply lower_edge 0 0
    · simp [triple,base,hv.le]
    all_goals norm_num [triple,base]

theorem replacement_edges (hv : 0 < v) (hu : u < 0) :
    segment ℝ ((0:ℝ),(0:ℝ)) ((1:ℝ),u) ⊆ frontier (convexHull ℝ (quadPoints v u)) ∧
    segment ℝ ((1:ℝ),u) ((3:ℝ),(0:ℝ)) ⊆ frontier (convexHull ℝ (quadPoints v u)) := by
  constructor
  · apply lower_edge u 0
    · norm_num [quadPoints,triple,base]; constructor <;> linarith
    all_goals norm_num [quadPoints,triple,base]
  · apply lower_edge (-u/2) (3*u/2)
    · norm_num [quadPoints,triple,base]; refine ⟨?_,?_,?_,?_⟩ <;> linarith
    all_goals norm_num [quadPoints,triple,base] <;> ring
