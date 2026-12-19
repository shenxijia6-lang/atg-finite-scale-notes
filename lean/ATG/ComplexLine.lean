import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Distance to the complex line spanned by an approximant. -/
namespace ATG
open Submodule
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def absoluteCosine (Y Z : E) := ‖inner ℂ Y Z‖ / (‖Y‖*‖Z‖)

theorem line_nearest (Y Z : E) :
    ‖Y - (ℂ ∙ Z).starProjection Y‖ ≤ ‖Y-Z‖ := by
  rw [starProjection_minimal]
  let x : ℂ ∙ Z := ⟨Z,Submodule.mem_span_singleton_self Z⟩
  exact ciInf_le (f := fun z : ℂ ∙ Z => ‖Y - (z:E)‖)
    ⟨0,Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ x

theorem line_cosine (Y Z : E) (hy : 0 < ‖Y‖) (hz : 0 < ‖Z‖) :
    ‖Y - (ℂ ∙ Z).starProjection Y‖^2 = ‖Y‖^2 * (1 - absoluteCosine Y Z ^ 2) := by
  have e := norm_sq_eq_add_norm_sq_starProjection Y (ℂ ∙ Z)
  rw [starProjection_orthogonal_val] at e
  rw [eq_sub_iff_add_eq'.mpr e.symm,starProjection_singleton,norm_smul,norm_div,
    RCLike.norm_ofReal,abs_of_nonneg (sq_nonneg _),absoluteCosine,
    norm_inner_symm (𝕜 := ℂ) Z Y]
  field_simp

theorem project_cosine {Y Z : E} {ε : ℝ} (hy : 0 < ‖Y‖)
    (hs : ε < 1) (hl : ‖Y-Z‖ ≤ ε*‖Y‖) :
    Z ≠ 0 ∧ ‖Y - (ℂ ∙ Z).starProjection Y‖ ≤ ε*‖Y‖ ∧
      1-ε^2 ≤ absoluteCosine Y Z ^ 2 := by
  have ne : Z ≠ 0 := by
    rintro rfl
    rw [sub_zero] at hl
    exact (not_lt.mpr hl) (mul_lt_of_lt_one_left hy hs)
  have b := (line_nearest Y Z).trans hl
  refine ⟨ne,b,?_⟩
  have h := pow_le_pow_left₀ (norm_nonneg _) b 2
  rw [line_cosine Y Z hy (norm_pos_iff.mpr ne),mul_pow,mul_comm (ε^2)] at h
  have r := (mul_le_mul_iff_right₀ (pow_pos hy 2)).mp h
  linarith
