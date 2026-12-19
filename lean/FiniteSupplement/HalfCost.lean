import FiniteSupplement.HalfModel

/-! Supplement, (6). The zero-based entries are the actual errors in the
single 3 × 3 × 3 output with b=q=1, not two separate matrix perturbations. -/
namespace ATG.FiniteSupplement
open ATGSupplement Real Finset
noncomputable section

theorem half_cost_units (x y z : ℕ) :
    cost3 (1/2) 0 x y z * log 2 = cost (1/2) (1/2) x y z := by
  rw [cost_units,show (1:ℝ)-1/2=1/2 by norm_num,
    side_zero (by norm_num : (0:ℝ) < 1/2)]

theorem half_price_iff (C : ℝ) :
    C ∈ actualPrices (1/2) false 3 1 1 1 (halfBudget 3) 0 ↔
      ∃ x y z, HalfOK x y z ∧ cost3 (1/2) 0 x y z = C := by
  constructor
  · rintro ⟨s, hs, T, adm, ⟨i, hi⟩, _⟩
    have e : s = 1 := by have := i.isLt; omega
    subst s
    rw [Fin.sum_univ_one] at adm
    rw [Subsingleton.elim i (0 : Fin 1)] at hi
    exact ⟨_, _, _, half_iff.mpr ⟨(T 0).maps,adm⟩, hi⟩
  · rintro ⟨x,y,z,hf,rfl⟩
    have rank := half_lower hf
    have p : 0 < x ∧ 0 < y ∧ 0 < z := by
      repeat' first | constructor | apply Nat.pos_of_ne_zero
      all_goals intro e; simp [e] at rank
    obtain ⟨T,e⟩ := half_iff.mp hf
    refine ⟨1, le_rfl, fun _ => ⟨x,y,z,p,T⟩, ?_, ⟨⟨0,rfl⟩,?_⟩⟩
    · rwa [Fin.sum_univ_one]
    · rintro _ ⟨_,rfl⟩
      exact le_rfl

theorem half_minimum :
    IsLeast (actualPrices (1/2) false 3 1 1 1 (halfBudget 3) 0) (B 6/2) ∧
    B 6/2 < B 3 ∧
    ∃ (T : Maps3 3 2 3 1) (G L : Out3 3), HalfData T.output G L ∧
      cost3 (1/2) 0 2 3 1 = B 6/2 := by
  obtain ⟨ok,price,save,lower⟩ := question_four
  have scale : B 6/2*log 2 = 1/2*log 6 := by
    rw [B,bits,Nat.cast_ofNat]
    field_simp [ln2pos.ne']
  have val : cost3 (1/2) 0 2 3 1 = B 6/2 := by
    apply mul_right_cancel₀ ln2pos.ne'
    rw [half_cost_units,scale,price]
  obtain ⟨T,a⟩ := half_iff.mp ok
  obtain ⟨G,L,h⟩ := (actual_half _).mp a
  refine ⟨⟨(half_price_iff _).mpr ⟨_,_,_,ok,val⟩,?_⟩,?_,T,G,L,h,val⟩
  · intro C hc
    obtain ⟨x,y,z,b,rfl⟩ := (half_price_iff C).mp hc
    apply (mul_le_mul_iff_of_pos_right ln2pos).mp
    rw [scale,half_cost_units]
    exact lower _ _ _ b
  · apply (mul_lt_mul_iff_of_pos_right ln2pos).mp
    rw [scale,B,bits,Nat.cast_ofNat,div_mul_cancel₀ _ ln2pos.ne']
    exact save

theorem half_value :
    F3 (1/2) false 3 1 1 1 (halfBudget 3) 0 = B 6/2 :=
  half_minimum.1.csInf_eq

theorem not_halfUnit : ¬ halfUnitQuestion := by
  unfold halfUnitQuestion
  rw [half_value]
  exact half_minimum.2.1.not_ge

end
end ATG.FiniteSupplement
