import ATG.Results
import Mathlib.Analysis.Convex.Extreme

/-! Geometric details at the endpoints of the statements. -/
namespace ATG
open Set Real
noncomputable section

theorem triangle_distances (a h : ℝ) (x y z : ℕ) :
    cost3 a h x y z = dist (point (0,0)) (point (a,h))*B x +
      dist (point (1,0)) (point (a,h))*B y + dist (point (0,0)) (point (1,0))*B z := by
  rw [← length_dist,← length_dist,← length_dist]
  have e : side (a-1) h = side (1-a) h := by
    rw [show a-1 = -(1-a) by ring]
    simp only [side,neg_sq]
  simp [cost3,length,e,side_zero (by norm_num : (0:ℝ) < 1)]

theorem delta_uniform {η a : ℝ} (hη : 0 < η) (ha : η ≤ a) (hb : a ≤ 1-η) (h : ℝ) :
    |delta a h - h^2/(4*a*(1-a))| ≤ h^4/(8*η^3) := by
  apply (delta_error (hη.trans_le ha) (by linarith) h).trans
  have t : η ≤ 1-a := by linarith
  have p : h^4/(8*a^3) ≤ h^4/(8*η^3) := by gcongr
  have q : h^4/(8*(1-a)^3) ≤ h^4/(8*η^3) := by gcongr
  linarith

theorem region_distinct {R : ℕ} (hr : 1 ≤ R) {p : Layout} (h : p ∈ region R) :
    0 < d12 p ∧ 0 < d23 p ∧ 0 < d34 p ∧ 0 < d13 p ∧ 0 < d24 p ∧ 0 < d14 p := by
  obtain ⟨a,b,c,x,y,z,m⟩ := savings p
  have k : (1:ℝ) ≤ R := by exact_mod_cast hr
  have l := (lt_div_iff₀ (show (0:ℝ) < 12*R by linarith)).mp h
  have s : saved p < shortest p := by nlinarith
  unfold routeLength at z
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem moving_vertex {v u : ℝ} (hv : 0 < v) (hu : u ≤ v/2) :
    ((1:ℝ),u) ∈ (convexHull ℝ (quadPoints v u)).extremePoints ℝ ↔ u < 0 := by
  constructor
  · intro h
    by_contra! hn
    rw [interior_hull hv hu hn] at h
    have p := extremePoints_convexHull_subset h
    norm_num [triple,base] at p
  · intro neg
    let S := {x : Plane | x = (1,u) ∨ u < x.2}
    have low {x : Plane} (hx : x ∈ S) : u ≤ x.2 := by
      rcases hx with rfl|p
      · exact le_rfl
      · exact p.le
    have rising {x y : Plane} (hx : u < x.2) (hy : y ∈ S) {a b : ℝ}
        (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) : u < (a • x + b • y).2 := by
      change u < a*x.2+b*y.2
      nlinarith [mul_le_mul_of_nonneg_left (low hy) hb.le]
    have convex : Convex ℝ S := by
      rw [convex_iff_forall_pos]
      intro x hx y hy a b ha hb hab
      rcases hx with rfl|hx
      · rcases hy with rfl|hy
        · left; rw [← add_smul,hab,one_smul]
        · right; rw [add_comm]
          exact rising hy (Or.inl rfl) hb ha ((add_comm ..).trans hab)
      · exact Or.inr (rising hx hy ha hb hab)
    have sub : quadPoints v u ⊆ S := by
      simp [quadPoints,triple,base,S,insert_subset_iff,neg,neg.trans hv]
    have le := convexHull_min sub convex
    rw [mem_extremePoints_iff_left]
    refine ⟨subset_convexHull ℝ _ (mem_insert _ _),?_⟩
    rintro x hx y hy ⟨a,b,ha,hb,hab,e⟩
    rcases le hx with p|p
    · exact p
    · have t := rising p (le hy) ha hb hab
      rw [e] at t
      exact (lt_irrefl u t).elim
