import ATG.Positions
import ATG.Hull
import Mathlib.Analysis.Calculus.Taylor

/-! Taylor polynomials at height zero. In the four-point case the
polynomial is for the exterior formula, restricted to the negative
side. No second derivative across the change of hull is used. -/
namespace ATG
open Real Asymptotics Filter Topology
noncomputable section

variable {a b η v : ℝ}

theorem side_derivative (ha : 0 < a) (x : ℝ) :
    HasDerivAt (side a) (x / side a x) x := by
  have p : 0 < a^2+x^2 := by positivity
  have h := (((hasDerivAt_id' x).pow 2).const_add (a^2)).sqrt p.ne'
  convert h using 1 <;> try rfl
  simp [side]
  ring

theorem side_second_zero (ha : 0 < a) :
    HasDerivAt (fun x => x / side a x) (1/a) 0 := by
  have e : side a 0 ≠ 0 := (side_zero ha).symm ▸ ha.ne'
  have h := (hasDerivAt_id' (0:ℝ)).div (side_derivative ha 0) e
  convert h using 1 <;> try rfl
  rw [side_zero ha]
  field_simp
  ring

theorem bend_taylor (ha : 0 < a) (hb : 0 < b) (h : ℝ) :
    taylorWithinEval (fun x => (side a x + side b x - (a+b))/2) 2 Set.univ 0 h =
      (1/a+1/b)/4*h^2 := by
  let f := fun x => (side a x + side b x - (a+b))/2
  have d : deriv f = fun x => (x/side a x + x/side b x)/2 :=
    funext fun x => ((((side_derivative ha x).add (side_derivative hb x)).sub_const (a+b)).div_const 2).deriv
  have d0 : deriv f 0 = 0 := by rw [d]; simp
  have d2 : deriv (deriv f) 0 = (1/a+1/b)/2 := by
    rw [d]
    exact (((side_second_zero ha).add (side_second_zero hb)).div_const 2).deriv
  have f0 : f 0 = 0 := by simp [f,side_zero ha,side_zero hb]
  change taylorWithinEval f 2 Set.univ 0 h = _
  rw [taylorWithinEval_succ _ 1,taylorWithinEval_succ _ 0,taylor_within_zero_eval,
    iteratedDerivWithin_univ,iteratedDerivWithin_univ,iteratedDeriv_succ (n := 1),iteratedDeriv_one,
    d0,d2,f0]
  norm_num
  ring

theorem delta_taylor (ha : 0 < a) (hb : a < 1) (h : ℝ) :
    taylorWithinEval (delta a) 2 Set.univ 0 h = h^2/(4*a*(1-a)) := by
  have q := sub_pos.mpr hb
  have e := bend_taylor ha q h
  rw [add_sub_cancel] at e
  refine e.trans ?_
  field_simp
  ring

theorem delta_taylor_uniform (hp : 0 < η) (ha : η ≤ a) (hb : a ≤ 1-η) (h : ℝ) :
    |delta a h - taylorWithinEval (delta a) 2 Set.univ 0 h| ≤ h^4/(8*η^3) := by
  rw [delta_taylor (hp.trans_le ha) (by linarith)]
  exact delta_uniform hp ha hb h

theorem delta_bigO (ha : 0 < a) (hb : a < 1) :
    (fun h => delta a h - h^2/(4*a*(1-a))) =O[𝓝 (0:ℝ)] (fun h => h^4) := by
  let r := min a (1-a)
  have p : 0 < r := lt_min ha (sub_pos.mpr hb)
  refine IsBigO.of_bound (1/(8*r^3)) (Eventually.of_forall fun h => ?_)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ h^4),
    div_mul_eq_mul_div,one_mul]
  rw [← delta_taylor ha hb]
  exact delta_taylor_uniform p (min_le_left _ _) (by linarith [show r ≤ 1-a from min_le_right _ _]) h

theorem exterior_taylor (u : ℝ) :
    taylorWithinEval outside 2 Set.univ 0 u = 3/8*u^2 := by
  have h := bend_taylor (a := 1) (b := 2) (by norm_num) (by norm_num) u
  rw [show (1:ℝ)+2=3 by norm_num,show ((1:ℝ)/1+1/2)/4=3/8 by norm_num] at h
  exact h

theorem exterior_taylor_error (hv : 0 < v) {u : ℝ} (hu : u < 0) :
    |movingHull v u - movingHull v 0 - taylorWithinEval outside 2 Set.univ 0 u| ≤
      9/128*u^4 := by
  rw [exterior_taylor]
  exact moving_hull_error hv hu

theorem exterior_bigO (hv : 0 < v) :
    (fun u => movingHull v u - movingHull v 0 - 3/8*u^2) =O[𝓝[<] (0:ℝ)] (fun u => u^4) := by
  refine IsBigO.of_bound (9/128) ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  change u < 0 at hu
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ u^4)]
  exact moving_hull_error hv hu

