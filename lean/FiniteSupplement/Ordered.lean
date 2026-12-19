import FiniteSupplement.EndpointPrice
import Mathlib.Data.Fin.Tuple.Sort

/-! Supplement, lines 94–109. Order the three *edges*, carrying their
widths along. Restore the original Euclidean unit after normalizing by
the longest edge in four_bound. -/
namespace ATG.FiniteSupplement
open ATGSupplement Real Finset
noncomputable section

variable {x y z : ℕ}

theorem single_of_uvw (p : 0 < x ∧ 0 < y ∧ 0 < z)
    {u : Fin 4 → Fin x → Fin z → ℂ} {v : Fin 4 → Fin y → Fin z → ℂ}
    {w : Fin 4 → Fin x → Fin y → ℂ} (h : uvw u v w) : Single 4 x y z := by
  let T : Tri (Fin 4) x y z := ⟨u,fun j s b => v j b s,w⟩
  refine single_iff.mpr ⟨p,T.maps,T.exact_iff.mpr ?_⟩
  intro i j k
  have t := h i j k
  rw [sum_comm] at t
  simp_rw [show ∀ a : Fin x, (∑ s, ∑ b, u i a s*v j b s*w k a b) =
    ∑ b, ∑ s, u i a s*v j b s*w k a b from fun _ => Finset.sum_comm] at t
  change (∑ a, ∑ b, ∑ s, u i a s*v j b s*w k a b) = _
  rw [t]
  split_ifs <;> simp_all

theorem four_swap (h : Single 4 x y z) : Single 4 y x z := by
  obtain ⟨_,_,_,v⟩ := h.to_uvw
  exact single_of_uvw ⟨h.2.1,h.1,h.2.2.1⟩ v.swap

theorem four_rotate (h : Single 4 x y z) : Single 4 z x y := by
  obtain ⟨_,_,_,v⟩ := h.to_uvw
  exact single_of_uvw ⟨h.2.2.1,h.1,h.2.1⟩ v.rotate

def Feasible4 (w : Fin 3 → ℕ) := Single 4 (w 0) (w 1) (w 2)

theorem reorder_four {w : Fin 3 → ℕ} (σ : Equiv.Perm (Fin 3)) (h : Feasible4 w) :
    Feasible4 (w ∘ σ) := by
  have step (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      Single 4 (w i) (w j) (w k) := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | contradiction | exact h | exact four_swap h | exact four_rotate h |
        exact four_rotate (four_rotate h) | exact four_swap (four_rotate h) |
        exact four_swap (four_rotate (four_rotate h))
  exact step _ _ _ (σ.injective.ne (by decide : (0:Fin 3) ≠ 1))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide))

def weighted (d : Fin 3 → ℝ) (w : Fin 3 → ℕ) : ℝ := ∑ i, d i * B (w i)

theorem reorder_weight (d : Fin 3 → ℝ) (w : Fin 3 → ℕ) (σ : Equiv.Perm (Fin 3)) :
    weighted (d ∘ σ) (w ∘ σ) = weighted d w :=
  Equiv.sum_comp σ (fun i => d i * B (w i))

/-- The two successive cuts in the price decomposition on lines 103–106. -/
theorem ordered_breakdown (d : Fin 3 → ℝ) {w : Fin 3 → ℕ} (h : Feasible4 w) :
    weighted d w =
      d 0*B (w 0*w 1*w 2) + (d 1-d 0)*B (w 1*w 2) + (d 2-d 1)*B (w 2) := by
  obtain ⟨p,q,r,_⟩ := h
  rw [weighted,Fin.sum_univ_three,B_mul (Nat.mul_pos p q) r,B_mul q r,B_mul p q]
  ring

theorem ordered_four {d : Fin 3 → ℝ} {w : Fin 3 → ℕ} (hp : 0 < d (0 : Fin 3)) (h12 : d 0 ≤ d 1) (h23 : d 1 ≤ d 2)
    (h : Feasible4 w) :
    2*(d 0+d 1) ≤ weighted d w ∧
      (d 1 < d 2 → weighted d w ≤ 2*(d 0+d 1) → w = ![4,4,1]) := by
  have pos : 0 < d 2 := hp.trans_le (h12.trans h23)
  have b := four_bound (div_pos hp pos) (div_le_div_of_nonneg_right h12 pos.le)
    ((div_le_one pos).mpr h23) h
  have e : cost (d 0 / d 2) (d 1 / d 2) (w 0) (w 1) (w 2) * d 2 =
      weighted d w * log 2 := by
    rw [weighted,Fin.sum_univ_three]
    unfold cost B bits
    field_simp [ln2pos.ne']
  have e' : (d 0 / d 2 + d 1 / d 2) * log 4 * d 2 = 2*(d 0 + d 1) * log 2 := by
    have t := bits_four
    rw [B,bits,Nat.cast_ofNat,div_eq_iff ln2pos.ne'] at t
    rw [t]
    field_simp
  have a := mul_le_mul_of_nonneg_right b.1 pos.le
  rw [e,e'] at a
  refine ⟨(mul_le_mul_iff_of_pos_right ln2pos).mp a,?_⟩
  intro hs hc
  have u := mul_le_mul_of_nonneg_right hc ln2pos.le
  rw [← e,← e'] at u
  obtain ⟨h0,h1,h2⟩ := b.2 ((div_lt_one pos).mpr hs)
    ((mul_le_mul_iff_of_pos_right pos).mp u)
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem ordered_tree (d : Fin 3 → ℝ) :
    Feasible4 ![4,4,1] ∧ weighted d ![4,4,1] = 2*(d 0+d 1) := by
  refine ⟨tree_single (by decide : 0 < 4),?_⟩
  rw [weighted,Fin.sum_univ_three]
  change d 0*B 4 + d 1*B 4 + d 2*B 1 = _
  rw [bits_four,B_one]
  ring

theorem ordered_tie {d : Fin 3 → ℝ} (e : d 1 = d 2) :
    Feasible4 ![4,2,2] ∧ weighted d ![4,2,2] = 2*(d 0+d 1) := by
  refine ⟨alternative_four,?_⟩
  rw [weighted, Fin.sum_univ_three]
  change d 0*B 4 + d 1*B 2 + d 2*B 2 = _
  rw [e,bits_four,B_two]
  ring

end
end ATG.FiniteSupplement
