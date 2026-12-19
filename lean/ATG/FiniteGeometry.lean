import ATG.Perimeter
import ATG.Region

/-! The support integral on a finite set, including an arbitrary segment
and a singleton. -/
namespace ATG
open Set Real intervalIntegral
noncomputable section

theorem support_continuous {S : Set Plane} (h : S.Finite) : Continuous (support S) := by
  induction S, h using Set.Finite.induction_on with
  | empty => unfold support; simp only [image_empty]; exact continuous_const
  | @insert p S _ hf ih =>
    obtain rfl|hn := S.eq_empty_or_nonempty
    · have h : support (insert p ∅) = fun θ => proj θ p := by ext; simp [support]
      rw [h]; unfold proj; fun_prop
    · rw [show support (insert p S) = fun θ => max (proj θ p) (support S θ) from
        funext (support_insert hf hn p)]
      exact Continuous.max (by unfold proj; fun_prop) ih

theorem finite_semi {S : Set Plane} (h : S.Finite) (hn : S.Nonempty) :
    semi (convexHull ℝ S) = semi S := by rw [semi,semi,support_hull h hn]

theorem semi_singleton (p : Plane) : semi {p} = 0 := by
  unfold semi
  rw [mean_pair (support_continuous (finite_singleton p))]
  have e (θ : ℝ) : support {p} θ + support {p} (θ+π) = 0 := by simp [support,proj_pi]
  simp_rw [e]
  simp

theorem semi_mono {S T : Set Plane} (ht : T.Finite) (hn : S.Nonempty) (h : S ⊆ T) :
    semi S ≤ semi T := by
  have hs := ht.subset h
  unfold semi meanSupport
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply integral_mono_on (by positivity) ((support_continuous hs).intervalIntegrable _ _)
    ((support_continuous ht).intervalIntegrable _ _)
  intro θ _
  exact csSup_le (hn.image _) (fun _ hp => le_csSup (ht.image _).bddAbove (image_mono h hp))

theorem semi_nonneg {S : Set Plane} (h : S.Finite) (hn : S.Nonempty) : 0 ≤ semi S := by
  obtain ⟨p,hp⟩ := hn
  rw [← semi_singleton p]
  exact semi_mono h (singleton_nonempty p) (singleton_subset_iff.mpr hp)

theorem integral_line_all (x y : ℝ) :
    (∫ θ in (0:ℝ)..π, |proj θ (x,y)|) = 2*side x y := by
  rcases lt_trichotomy 0 x with pos|e|neg
  · exact integral_line pos y
  · subst x
    have eq : (∫ θ in (0:ℝ)..π, |sin θ|) = 2 := by
      calc
        _ = ∫ θ in (0:ℝ)..π, sin θ := by
          apply integral_congr
          rw [uIcc_of_le pi_pos.le]
          exact fun θ hθ => abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
        _ = _ := by rw [integral_sin]; simp; norm_num
    simp only [proj,zero_mul,zero_add,abs_mul,integral_const_mul,eq,side,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,sqrt_sq_eq_abs,mul_comm]
  · have eq (θ : ℝ) : |proj θ (x,y)| = |proj θ (-x,-y)| := by
      rw [show proj θ (-x,-y) = -proj θ (x,y) by unfold proj; ring,abs_neg]
    simp_rw [eq]
    rw [integral_line (neg_pos.mpr neg)]
    simp [side]

theorem semi_pair (p q : Plane) : semi {p,q} = length p q := by
  unfold semi
  rw [mean_pair (support_continuous (by simp))]
  have eq (θ : ℝ) : support {p,q} θ + support {p,q} (θ+π) =
      |proj θ (q.1-p.1,q.2-p.2)| := by
    rw [support_insert (finite_singleton _) (singleton_nonempty _),
      support_insert (finite_singleton _) (singleton_nonempty _)]
    have t : proj θ (q.1-p.1,q.2-p.2) = proj θ q - proj θ p := by unfold proj; ring
    simp only [t,support,image_singleton,csSup_singleton,proj_pi,abs_eq_max_neg,max_def]
    grind
  simp_rw [eq]
  rw [integral_line_all,length]
  ring

theorem semi_wire (p q : Plane) : semi (convexHull ℝ ({p,q} : Set Plane)) = length p q := by
  rw [finite_semi (by simp) (by simp),semi_pair]
