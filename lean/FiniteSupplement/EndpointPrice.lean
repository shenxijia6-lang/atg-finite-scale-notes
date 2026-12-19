import FiniteSupplement.Endpoint

/-! Supplement, lines 109–111. The right-hand neighborhood excludes h=0.
The upper endpoint belongs to the tie case, not to the uniqueness interval. -/
namespace ATG.FiniteSupplement
open Filter Topology Real
noncomputable section

theorem bits_four : B 4 = 2 := by
  have e := B_pow 2 2
  rw [B_two] at e
  norm_num at e
  exact e

theorem endpoint_squares (h : ℝ) :
    (side (h/10) h)^2 = 101*h^2/100 ∧
      (side (1-h/10) h)^2 = 1-h/5+101*h^2/100 := by
  rw [side_sq,side_sq]
  constructor <;> ring

theorem endpoint_cost_units (h : ℝ) :
    (2*(side (h/10) h + side (1-h/10) h)) * log 2 =
      (side (h/10) h + side (1-h/10) h) * log 4 := by
  have v : log 4 = 2 * log 2 := by
    have e := bits_four
    rw [B,bits, Nat.cast_ofNat, div_eq_iff ln2pos.ne'] at e
    exact e
  rw [v]; ring

theorem endpoint_open (h : ℝ) (hp : 0 < h) (hu : h < 20/101) :
    let l := side (h/10) h
    let r := side (1-h/10) h
    l < 1 ∧ r < 1 ∧ IsLeast (exactPrices3 (h/10) h 4 1) (2*(l+r)) ∧
      ∀ T : Term 4, T.maps.output = shared3 4 → T.cost (h/10) h ≤ 2*(l+r) →
        T.x = 4 ∧ T.y = 4 ∧ T.z = 1 := by
  obtain ⟨tr,_,test⟩ := ATGSupplement.question_two h hp hu
  obtain ⟨sl,sr⟩ := endpoint_squares h
  have r : side (1-h/10) h < 1 := by nlinarith [mul_pos hp (sub_pos.mpr hu)]
  have l : side (h/10) h < 1 := by nlinarith [mul_pos hp (sub_pos.mpr hu)]
  refine ⟨l,r,⟨exact_price_iff.mpr ⟨4,4,1,tr,?_⟩,?_⟩,?_⟩
  · rw [(tree_tensor 4 _ _).2.1,bits_four,mul_comm]
  · intro C hC
    obtain ⟨x,y,z,hf,rfl⟩ := exact_price_iff.mp hC
    apply (mul_le_mul_iff_of_pos_right ln2pos).mp
    rw [endpoint_cost_units,cost_units]
    exact (test x y z hf).1
  · intro T e b
    have scaled := mul_le_mul_of_nonneg_right b ln2pos.le
    rw [endpoint_cost_units,Term.cost,cost_units] at scaled
    exact (test _ _ _ (single_of_maps _ T.pos e)).2 scaled

theorem endpoint : endpointQuestion := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 20/101)] with h hh
  rw [show (1:ℝ)/10*h=h/10 by ring]
  exact (endpoint_open h hh.1 hh.2).2.2.1.csInf_eq

/-- Two different realizable width triples at the endpoint. -/
theorem endpoint_tie :
    let h : ℝ := 20/101
    let l := side (h/10) h
    let r := side (1-h/10) h
    0 < l ∧ l < 1 ∧ r = 1 ∧
    IsLeast (exactPrices3 (h/10) h 4 1) (2*(l+r)) ∧
    (∃ T : Maps3 4 4 4 1, T.output = shared3 4 ∧ cost3 (h/10) h 4 4 1 = 2*(l+r)) ∧
    (∃ T : Maps3 4 4 2 2, T.output = shared3 4 ∧ cost3 (h/10) h 4 2 2 = 2*(l+r)) := by
  intro h l r
  have hp : 0 < h := by norm_num [h]
  have hl : 0 < l := by unfold l side; positivity
  have eq : r = 1 := by
    unfold r
    have a := (endpoint_squares h).2
    have b : (side (1-h/10) h)^2 = 1 := by rw [a]; norm_num [h]
    nlinarith [side_ge (1-h/10) h,show h = 20/101 by rfl]
  have low : l < 1 := by
    have a : l^2 = 101*h^2/100 := (endpoint_squares h).1
    rw [show h = 20/101 by rfl] at a
    nlinarith
  have e : cost3 (h/10) h 4 4 1 = 2*(l+r) := by
    rw [(tree_tensor 4 _ _).2.1,bits_four,mul_comm]
  have t := (tree_tensor 4 (h/10) h).1
  obtain ⟨T,o⟩ := (single_iff.mp alternative_four).2
  refine ⟨hl,low,eq,⟨exact_price_iff.mpr ⟨4,4,1,ATGSupplement.tree_single (by decide),e⟩,?_⟩,
    ⟨_,t,e⟩,⟨T,o,?_⟩⟩
  · intro C hC
    obtain ⟨x,y,z,hf,rfl⟩ := exact_price_iff.mp hC
    apply (mul_le_mul_iff_of_pos_right ln2pos).mp
    have b := (ATGSupplement.four_bound hl (low.le.trans_eq eq.symm) eq.le hf).1
    exact (endpoint_cost_units h).trans_le (b.trans_eq (cost_units _ _ _ _ _).symm)
  · change l * B 4 + r * B 2 + B 2 = _
    rw [eq,bits_four,B_two]; ring

end
end ATG.FiniteSupplement
