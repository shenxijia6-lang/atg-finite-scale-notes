import ATG.TensorFour
import ATG.Hull
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace ATG
open Real Set
noncomputable section

-- Euclidean distances, independent of the product norm on coordinate pairs.
def point (P : Plane) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![P.1,P.2]
def length (P Q : Plane) := side (Q.1-P.1) (Q.2-P.2)

theorem length_dist (P Q : Plane) : length P Q = dist (point P) (point Q) := by
  rw [dist_comm, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [point,Real.dist_eq,length,side,sq_abs]

theorem length_triangle (P Q T : Plane) : length P T ≤ length P Q + length Q T := by
  simp only [length_dist]
  exact dist_triangle _ _ _

abbrev Layout := Plane × Plane × Plane × Plane
def d12 (p : Layout) := length p.1 p.2.1
def d23 (p : Layout) := length p.2.1 p.2.2.1
def d34 (p : Layout) := length p.2.2.1 p.2.2.2
def d13 (p : Layout) := length p.1 p.2.2.1
def d24 (p : Layout) := length p.2.1 p.2.2.2
def d14 (p : Layout) := length p.1 p.2.2.2
def routeLength (p : Layout) := d12 p+d23 p+d34 p
def shortest (p : Layout) := min (d12 p) (min (d23 p) (d34 p))
def saved (p : Layout) := max (d12 p+d23 p-d13 p)
  (max (d23 p+d34 p-d24 p) (routeLength p-d14 p))
def region (R : ℕ) := {p : Layout | saved p < shortest p / (12*R)}

theorem region_open (R : ℕ) : IsOpen (region R) := by
  simp only [region,saved,shortest,routeLength,d12,d23,d34,d13,d24,d14,length,side]
  apply isOpen_lt <;> fun_prop

theorem region_nonempty {R : ℕ} (hr : 0 < R) : (region R).Nonempty := by
  refine ⟨((0,0),(1,0),(2,0),(3,0)),?_⟩
  change saved _ < shortest _ / (12*R)
  norm_num [saved,shortest,routeLength,d12,d23,d34,d13,d24,d14,length,
    side_zero (show (0:ℝ) < 1 by norm_num),side_zero (show (0:ℝ) < 2 by norm_num),
    side_zero (show (0:ℝ) < 3 by norm_num)]
  positivity

theorem savings (p : Layout) :
    shortest p ≤ d12 p ∧ shortest p ≤ d23 p ∧ shortest p ≤ d34 p ∧
    d12 p+d23 p-d13 p ≤ saved p ∧ d23 p+d34 p-d24 p ≤ saved p ∧
    routeLength p-d14 p ≤ saved p ∧ 0 ≤ saved p := by
  have t : 0 ≤ d12 p+d23 p-d13 p := sub_nonneg.mpr (length_triangle p.1 p.2.1 p.2.2.1)
  exact ⟨min_le_left ..,(min_le_right ..).trans (min_le_left ..),
    (min_le_right ..).trans (min_le_right ..),le_max_left ..,
    (le_max_left ..).trans (le_max_right ..),(le_max_right ..).trans (le_max_right ..),
    t.trans (le_max_left ..)⟩

def layoutPrices (p : Layout) (noG : Bool) (N Q : ℕ) (ε : ℝ) :=
  tensorPrices4 (d12 p) (d23 p) (d34 p) (d13 p) (d24 p) (d14 p) noG N Q ε

theorem Q {N precision : ℕ} {ε : ℝ} (hn : 1 ≤ N) (hq : 1 ≤ precision)
    (he : 0 ≤ ε) (hs : ε < 1) (noG : Bool) (p : Layout)
    (small : p ∈ region (retain N 0 ε)) :
    IsLeast (layoutPrices p noG N precision ε) (routeLength p * B (retain N 0 ε)) := by
  obtain ⟨a,b,c,g,h,l,m⟩ := savings p
  rw [layoutPrices,tensor_prices4_eq _ _ _ _ _ _ _ _ _ he]
  exact quad_least hn hq he hs a b c g h l m small noG

theorem Q_unique {N precision a b c x y z : ℕ} {ε : ℝ} {noG : Bool}
    (hn : 1 ≤ N) (hq : 1 ≤ precision) (he : 0 ≤ ε) (hs : ε < 1) (p : Layout)
    (small : p ∈ region (retain N 0 ε)) (t : Maps4 N a b c x y z)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hg : Admissible (coeff4 N) (shared4 N) t.output 0 precision ε noG)
    (hmin : IsLeast (layoutPrices p noG N precision ε)
      (cost4 (d12 p) (d23 p) (d34 p) (d13 p) (d24 p) (d14 p) a b c x y z)) :
    a = retain N 0 ε ∧ b = retain N 0 ε ∧ c = retain N 0 ε ∧ x = 1 ∧ y = 1 ∧ z = 1 := by
  obtain ⟨d,e,f,g,h,l,m⟩ := savings p
  rw [layoutPrices,tensor_prices4_eq _ _ _ _ _ _ _ _ _ he] at hmin
  rw [admissible_four he,Maps4.coeff] at hg
  exact quad_unique hn hq he hs d e f g h l m small t.rows ha hb hc hx hy hz hg hmin

def moving (v u : ℝ) : Layout := ((0,0),(1,u),(2,v),(3,0))

theorem moving_prices (v u : ℝ) (N Q : ℕ) {ε : ℝ} (he : 0 ≤ ε) (noG : Bool) :
    layoutPrices (moving v u) noG N Q ε = movingSet N Q ε noG v u := by
  unfold layoutPrices movingSet
  rw [tensor_prices4_eq _ _ _ _ _ _ _ _ _ he]
  norm_num [d12,d23,d34,d13,d24,d14,length,moving,show side 1 (-v) = side 1 v by simp [side],
    show side 2 (-u) = side 2 u by simp [side],side_zero (show (0:ℝ) < 3 by norm_num)]
