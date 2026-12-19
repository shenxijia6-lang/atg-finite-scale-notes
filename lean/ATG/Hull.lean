import ATG.Perimeter
import ATG.QuadModel

namespace ATG
open Set Real Filter Topology
noncomputable section

def quadPoints (v u : ℝ) := insert ((1:ℝ),u) (triple 3 2 v)
def movingHull (v u : ℝ) := semi (convexHull ℝ (quadPoints v u))
def fixedSemi (v : ℝ) := (3+side 2 v+side 1 v)/2

variable {v u : ℝ}

theorem interior_test (hv : 0 < v) (hu : u ≤ v/2) :
    ((1:ℝ),u) ∈ convexHull ℝ (triple 3 2 v) ↔ 0 ≤ u := by
  let S := triple 3 2 v
  have h := convex_convexHull ℝ S
  constructor
  · intro hm
    have a : S ⊆ {p : Plane | 0 ≤ p.2} := by
      simp [S,triple,base,insert_subset_iff,hv.le]
    exact convexHull_min a (convex_halfSpace_ge (LinearMap.snd ℝ ℝ ℝ).isLinear 0) hm
  · intro p
    have A : ((0:ℝ),(0:ℝ)) ∈ convexHull ℝ S := subset_convexHull ℝ _ (by simp [S,triple,base])
    have C : ((2:ℝ),v) ∈ convexHull ℝ S := subset_convexHull ℝ _ (by simp [S,triple])
    have D : ((3:ℝ),(0:ℝ)) ∈ convexHull ℝ S := subset_convexHull ℝ _ (by simp [S,triple,base])
    have E : ((1:ℝ),(0:ℝ)) ∈ convexHull ℝ S := by
      convert h A D (show 0 ≤ (2:ℝ)/3 by norm_num) (show 0 ≤ (1:ℝ)/3 by norm_num)
        (by norm_num) using 1
      norm_num
    have F : ((1:ℝ),v/2) ∈ convexHull ℝ S := by
      convert h A C (show 0 ≤ (1:ℝ)/2 by norm_num) (show 0 ≤ (1:ℝ)/2 by norm_num)
        (by norm_num) using 1
      ext <;> simp; ring
    have t : 0 ≤ 1-2*u/v := sub_nonneg.mpr ((div_le_iff₀ hv).mpr (by linarith))
    convert h E F t (show 0 ≤ 2*u/v by positivity) (by ring) using 1
    ext <;> simp; field_simp

theorem interior_hull (hv : 0 < v) (hu : u ≤ v/2) (p : 0 ≤ u) :
    convexHull ℝ (quadPoints v u) = convexHull ℝ (triple 3 2 v) := by
  apply Set.Subset.antisymm
  · exact convexHull_min (insert_subset_iff.mpr
      ⟨(interior_test hv hu).mpr p,subset_convexHull ℝ _⟩) (convex_convexHull ℝ _)
  · exact convexHull_mono (subset_insert _ _)

theorem exterior_support (hv : 0 ≤ v) (hu : u ≤ 0) (θ : ℝ) :
    support (quadPoints v u) θ =
      support (triple 3 1 u) θ + support (triple 3 2 v) θ - support (base 3) θ := by
  rw [quadPoints, support_insert (by simp [triple,base]) (by simp [triple]),
    support_triple,support_triple,support_base]
  rcases le_total 0 (sin θ) with h|h
  · have b : proj θ (1,u) ≤ max 0 (proj θ (3,0)) := by
      rw [le_max_iff]
      simp only [proj,one_mul,zero_mul,add_zero]
      have e := mul_nonpos_of_nonpos_of_nonneg hu h
      rcases le_total 0 (cos θ) with t|t
      · right; linarith
      · left; linarith
    rw [max_eq_right b, max_eq_right (b.trans (le_max_right _ _))]
    ring
  · have c : proj θ (2,v) ≤ max 0 (proj θ (3,0)) := by
      rw [le_max_iff]
      simp only [proj, zero_mul,add_zero]
      have e := mul_nonpos_of_nonneg_of_nonpos hv h
      rcases le_total 0 (cos θ) with t|t
      · right; linarith
      · left; linarith
    rw [max_eq_right c]
    ring

theorem moving_formula (hv : 0 < v) (hu : u ≤ v/2) :
    movingHull v u = fixedSemi v + hullDiff u := by
  unfold movingHull
  have h : semi (triple 3 2 v) = fixedSemi v := by
    rw [semi_triple (by norm_num) (by norm_num), show (3:ℝ)-2 = 1 by norm_num]
    rfl
  by_cases t : u < 0
  · have e : support (convexHull ℝ (quadPoints v u)) =
        fun θ => support (triple 3 1 u) θ + support (triple 3 2 v) θ - support (base 3) θ := by
      rw [support_hull (by simp [quadPoints,triple,base]) (by simp [quadPoints])]
      exact funext (exterior_support hv.le t.le)
    unfold semi
    rw [e,mean_add_sub (cont_triple ..) (cont_triple ..) (cont_base ..)]
    change semi (triple 3 1 u) + semi (triple 3 2 v) - semi (base 3) = _
    rw [h,semi_base (by norm_num),semi_triple (by norm_num) (by norm_num),
      show (3:ℝ)-1 = 2 by norm_num,hullDiff,if_pos t]
    unfold outside
    ring
  · rw [interior_hull hv hu (le_of_not_gt t),hullDiff,if_neg t,add_zero]
    exact (congrArg meanSupport (support_hull (by simp [triple,base])
      (by simp [triple]))).trans h

theorem moving_hull_deriv (hv : 0 < v) : HasDerivAt (movingHull v) 0 0 := by
  have eq : movingHull v =ᶠ[𝓝 0] fun u => fixedSemi v + hullDiff u := by
    filter_upwards [gt_mem_nhds (half_pos hv)] with x hx
    exact moving_formula hv (le_of_lt hx)
  exact eq.hasDerivAt_iff.mpr (hull_deriv.const_add _)

theorem moving_hull_error (hv : 0 < v) (hu : u < 0) :
    |movingHull v u - movingHull v 0 - 3/8*u^2| ≤ 9/128*u^4 := by
  rw [moving_formula hv (by linarith),moving_formula hv (by linarith),
      show hullDiff 0 = 0 by simp [hullDiff], add_zero,add_sub_cancel_left]
  exact hull_error hu

theorem moving_hull_coeff (hv : 0 < v) :
    Tendsto (fun u => (movingHull v u-movingHull v 0)/u^2) (𝓝[<] (0:ℝ)) (𝓝 (3/8)) := by
  apply outside_coeff.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  change u < 0 at hu
  rw [moving_formula hv (by linarith),moving_formula hv (by linarith),
    show hullDiff 0 = 0 by simp [hullDiff], add_zero,add_sub_cancel_left]

theorem quad_crossing {N Q : ℕ} {ε : ℝ}
    (hn : 1 ≤ N) (hQ : 1 ≤ Q) (he : 0 ≤ ε) (hs : ε < 1)
    (hr : 2 ≤ retain N 0 ε) (hv : 0 < v) (vs : v ≤ 1/(6*√(retain N 0 ε)))
    (noG : Bool) :
    let D := -v / side 1 v * B (retain N 0 ε)
    HasDerivAt (movingMin N Q ε noG v) D 0 ∧ D < 0 ∧ HasDerivAt (movingHull v) 0 0 :=
  ⟨(moving_deriv hn hQ he hs hr hv vs noG).1,(moving_deriv hn hQ he hs hr hv vs noG).2,
   moving_hull_deriv hv⟩
