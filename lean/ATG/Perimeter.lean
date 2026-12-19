import ATG.Support

namespace ATG
open Real Set intervalIntegral
noncomputable section

def base (l : ℝ) : Set Plane := {(0,0),(l,0)}
def triple (l a h : ℝ) : Set Plane := insert (a,h) (base l)

theorem support_insert {S : Set Plane} (hf : S.Finite) (hne : S.Nonempty)
    (p : Plane) (θ : ℝ) :
    support (insert p S) θ = max (proj θ p) (support S θ) := by
  unfold support
  rw [image_insert_eq, csSup_insert (hf.image _).bddAbove (hne.image _)]

theorem support_base (l θ : ℝ) : support (base l) θ = max 0 (proj θ (l,0)) := by
  unfold base
  rw [support_insert (finite_singleton _) (singleton_nonempty _)]
  simp [support,proj]

theorem support_triple (l a h θ : ℝ) :
    support (triple l a h) θ = max (proj θ (a,h)) (max 0 (proj θ (l,0))) := by
  unfold triple
  rw [support_insert (by simp [base]) (by simp [base]),support_base]

theorem cont_base (l : ℝ) : Continuous (support (base l)) := by
  simp_rw [show support (base l) = (fun θ => max 0 (proj θ (l,0))) from funext (support_base l)]
  unfold proj
  fun_prop

theorem cont_triple (l a h : ℝ) : Continuous (support (triple l a h)) := by
  rw [show support (triple l a h) = (fun θ => max (proj θ (a,h))
    (max 0 (proj θ (l,0)))) from funext (support_triple l a h)]
  unfold proj
  fun_prop

theorem proj_pi (p : Plane) (θ : ℝ) : proj (θ+π) p = -proj θ p := by
  simp only [proj,cos_add_pi,sin_add_pi]
  ring

theorem width_three (x y : ℝ) :
    max x (max 0 y) + max (-x) (max 0 (-y)) = (|x| + |y| + |y-x|)/2 := by
  simp only [abs_eq_max_neg,max_def]
  grind

theorem semi_base {l : ℝ} (hl : 0 < l) : semi (base l) = l := by
  unfold semi
  rw [mean_pair (cont_base _)]
  have w (θ : ℝ) : support (base l) θ + support (base l) (θ+π) = |proj θ (l,0)| := by
    rw [support_base,support_base,proj_pi]
    simp only [abs_eq_max_neg,max_def]
    grind
  simp_rw [w]
  rw [integral_line hl,side_zero hl]
  ring

theorem semi_triple {l a : ℝ} (ha : 0 < a) (hb : a < l) (h : ℝ) :
    semi (triple l a h) = (l + side a h + side (l-a) h)/2 := by
  have hl := lt_trans ha hb
  have p := sub_pos.mpr hb
  unfold semi
  rw [mean_pair (cont_triple _ _ _)]
  have w (θ : ℝ) : support (triple l a h) θ + support (triple l a h) (θ+π) =
      (|proj θ (a,h)| + |proj θ (l,0)| + |proj θ (l-a,-h)|)/2 := by
    rw [support_triple,support_triple,proj_pi,proj_pi,width_three]
    rw [show proj θ (l,0) - proj θ (a,h) = proj θ (l-a,-h) by unfold proj; dsimp; ring]
  simp_rw [w]
  have A : Continuous (fun θ => |proj θ (a,h)| + |proj θ (l,0)|) := by unfold proj; fun_prop
  have B (p : Plane) : Continuous (fun θ => |proj θ p|) := by unfold proj; fun_prop
  rw [integral_div, integral_add (A.intervalIntegrable _ _) ((B _).intervalIntegrable _ _),
    integral_add ((B _).intervalIntegrable _ _) ((B _).intervalIntegrable _ _),
    integral_line ha, integral_line hl, integral_line p, side_zero hl,
    show side (l-a) (-h) = side (l-a) h by simp [side]]
  ring

theorem triangle_semi {a : ℝ} (ha : 0 < a) (hb : a < 1) (h : ℝ) :
    semi (convexHull ℝ (triple 1 a h)) = 1+delta a h := by
  have e : semi (convexHull ℝ (triple 1 a h)) = semi (triple 1 a h) :=
    congrArg meanSupport (support_hull (by simp [triple,base]) (by simp [triple,base]))
  rw [e,semi_triple ha hb]
  unfold delta
  ring
