import FiniteSupplement.Path

/-! The exact single-term optimization in (7), with no grid flags or
normalization left in the statement. The C leg has the same repeated binary
alphabet as A and B. Fees use the prescribed Euclidean positions. -/
namespace ATG.FiniteSupplement
open Real
noncomputable section

theorem path_wire (n : ℕ) (hn : 16 ≤ n) :
    let δ := (2:ℝ)^(-(n:ℝ)/2)
    let h := √(δ+δ^2)
    let P := trianglePlacement (by norm_num : (0:ℝ)<1/2) (by norm_num : (1:ℝ)/2<1) h
    let Y := commonLabel (Fin 3) (by decide : 1 ≤ 2)
    let prices := {c : ℝ | ∃ L : WireTerm (Y.localPower n),
      L.output = Y.power n ∧ L.cost P = c}
    delta (1/2) h = δ ∧ prices = exactPrices3 (1/2) h (2^n) 1 ∧
    IsLeast prices ((1+2*δ)*n) ∧ (sInf prices-n)/(δ*n) = 2 ∧
    ∀ L : WireTerm (Y.localPower n), L.output = Y.power n →
      (L.cost P ≤ (1+2*δ)*n ↔
        L.input.widthAt {0,2} = 2^n ∧ L.input.widthAt {1,2} = 2^n ∧
        L.input.widthAt {0,1} = 1) := by
  rw [← (path_geometry n).1]
  intro δ h P Y prices
  have ha : (0:ℝ) < 1/2 := by norm_num
  have hb : (1:ℝ)/2 < 1 := by norm_num
  have hd : 1 ≤ 2 := by decide
  have cost (L : WireTerm (Y.localPower n)) :
      cost3 (1/2) h (L.input.widthAt {0,2}) (L.input.widthAt {1,2})
        (L.input.widthAt {0,1}) = L.cost P :=
    toTerm_cost (fromWords hd n L) ha hb h
  have same : prices = exactPrices3 (1/2) h (2^n) 1 := by
    ext C
    rw [exact_price_iff]
    constructor
    · rintro ⟨L,eq,rfl⟩
      have p : (toTerm (fromWords hd n L)).maps.output = shared3 (2^n) := by
        rw [toTerm_output,← fromWords_output,eq]
        exact word_target3 hd n
      exact ⟨_,_,_,single_of_maps _ (toTerm (fromWords hd n L)).pos p,cost L⟩
    · rintro ⟨x,y,z,hf,rfl⟩
      obtain ⟨⟨hx,hy,hz⟩,w⟩ := single_iff.mp hf
      obtain ⟨L,rfl,rfl,rfl,eq⟩ := (wordExact_iff hd n).mpr ⟨hx,hy,hz,w⟩
      exact ⟨L,eq,(cost L).symm⟩
  have least : IsLeast prices ((1+2*δ)*n) := same.symm ▸ (path_minimum n hn).1
  refine ⟨(half_sequence n).1,same,least,?_,?_⟩
  · rw [same]
    exact (path_formula n hn).2
  · intro L eq
    rw [← cost]
    constructor
    · exact (path_words n hn).2.2 _ _ _ ⟨L,rfl,rfl,rfl,eq⟩
    · rintro ⟨u,v,w⟩
      rw [u,v,w,(tree_tensor _ _ _).2.2, (show delta (1/2) h = δ from (half_sequence n).1),
        (path_geometry n).2.2.2]

end
end ATG.FiniteSupplement
