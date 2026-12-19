import FiniteSupplement.Ordered

/-! Theorem 2 on an arbitrary ordered list of three distinct plane points.
Each family may contain any number of parallel wires, or no wire on a pair. -/
namespace ATG.FiniteSupplement
open Finset
noncomputable section

def edgeLengths (P : Fin 3 ↪ Plane) : Fin 3 → ℝ :=
  ![length (P 0) (P 2), length (P 1) (P 2), length (P 0) (P 1)]

def edgeWidths (L : CommonWire 3 4) : Fin 3 → ℕ :=
  ![L.input.widthAt {0,2}, L.input.widthAt {1,2}, L.input.widthAt {0,1}]

theorem edge_positive (P : Fin 3 ↪ Plane) (i : Fin 3) : 0 < edgeLengths P i := by
  have aux (j k : Fin 3) (h : j ≠ k) : 0 < length (P j) (P k) := by
    rw [length_dist,dist_pos]
    intro eq
    exact h (P.injective (Prod.ext (congrArg (fun t => t (0 : Fin 2)) eq)
      (congrArg (fun t => t (1 : Fin 2)) eq)))
  fin_cases i
  · exact aux 0 2 (by decide)
  · exact aux 1 2 (by decide)
  · exact aux 0 1 (by decide)

theorem four_wires_price (P : Fin 3 ↪ Plane) (L : CommonWire 3 4) :
    L.cost P = weighted (edgeLengths P) (edgeWidths L) := by
  let t := emptyTriple 4 L.input
  have w (i : Fin 3) (s j : Fin 3) (e : (t.wireInput.readers i : Set (Fin 3)) = {s,j}) :=
    t.wireInput.wire_price P i e
  rw [WireTerm.cost,(tripleBundle 4 L.input L.wires).cost]
  change (∑ i : Fin 3, t.wireInput.weights P i) = _
  rw [Fin.sum_univ_three,w 0 0 2 (by ext; simp [Term.wireInput]),
      w 1 1 2 (by ext; simp [Term.wireInput]), w 2 0 1 (by ext; simp [Term.wireInput]),
      weighted, Fin.sum_univ_three]
  rfl

theorem wire_exact4 (L : CommonWire 3 4) :
    WireAdmissible L.output 0 1 0 true ↔ L.output = commonDiagonal (Fin 3) 4 := by
  rw [wire_error_three,exact_three,← common_diagonal_three]
  exact (asTriple 4).injective.eq_iff

theorem feasible_four (L : CommonWire 3 4) (e : L.output = commonDiagonal (Fin 3) 4) :
    Feasible4 (edgeWidths L) := by
  have eq : (toTerm L).maps.output = shared3 4 := by
    rw [toTerm_output,e,common_diagonal_three]
  exact single_of_maps _ (toTerm L).pos eq

theorem realize_four {w} (p : Feasible4 w) :
    ∃ L : CommonWire 3 4, L.output = commonDiagonal (Fin 3) 4 ∧ edgeWidths L = w := by
  obtain ⟨pos,T,e⟩ := single_iff.mp p
  let U : Term 4 := ⟨w 0,w 1,w 2,pos,T⟩
  refine ⟨U.asWire,(asTriple 4).injective ?_,?_⟩
  · rw [Term.asWire_output,common_diagonal_three]
    exact e
  · funext i
    fin_cases i
    · exact U.widths.1
    · exact U.widths.2.1
    · exact U.widths.2.2

/-- Use any nondecreasing length order. This includes ties for first place. -/
theorem four_points_by_length (P : Fin 3 ↪ Plane) (σ : Equiv.Perm (Fin 3))
    (hs : Monotone (edgeLengths P ∘ σ)) :
    let d := edgeLengths P ∘ σ
    let C := 2*(d 0+d 1)
    IsLeast (wireSingle P true 4 0 1 0) C ∧
    (∃ L : CommonWire 3 4, L.output = commonDiagonal (Fin 3) 4 ∧
      edgeWidths L ∘ σ = ![4,4,1] ∧ L.cost P = C) ∧
    (d 1 < d 2 → ∀ L : CommonWire 3 4, L.output = commonDiagonal (Fin 3) 4 →
      (L.cost P = C ↔ edgeWidths L ∘ σ = ![4,4,1])) ∧
    (d 1 = d 2 → ∃ L : CommonWire 3 4, L.output = commonDiagonal (Fin 3) 4 ∧
      edgeWidths L ∘ σ = ![4,2,2] ∧ L.cost P = C) := by
  intro d C
  have reprice (L : CommonWire 3 4) : L.cost P = weighted d (edgeWidths L ∘ σ) :=
    (four_wires_price P L).trans (reorder_weight _ _ _).symm
  have realize {w} (h : Feasible4 w ∧ weighted d w = C) :
      ∃ L : CommonWire 3 4, L.output = commonDiagonal (Fin 3) 4 ∧
        edgeWidths L ∘ σ = w ∧ L.cost P = C := by
    obtain ⟨L,e,l⟩ := realize_four (reorder_four σ.symm h.1)
    have hw : edgeWidths L ∘ σ = w := by rw [l]; funext i; simp
    exact ⟨L,e,hw,by rw [reprice,hw,h.2]⟩
  have bound (L : CommonWire 3 4) (e : L.output = commonDiagonal (Fin 3) 4) :=
    ordered_four (d := d) (edge_positive P (σ 0))
      (hs (by decide : (0:Fin 3) ≤ 1)) (hs (by decide : (1:Fin 3) ≤ 2))
      (reorder_four σ (feasible_four L e))
  obtain ⟨L,e,wt,v⟩ := realize (ordered_tree d)
  refine ⟨⟨⟨L,(wire_exact4 L).mpr e,v⟩,?_⟩,⟨L,e,wt,v⟩,?_,fun eq => realize (ordered_tie eq)⟩
  · rintro _ ⟨W,u,rfl⟩
    rw [reprice]
    exact (bound W ((wire_exact4 W).mp u)).1
  · intro h W ew
    rw [reprice]
    exact ⟨fun b => (bound W ew).2 h b.le, fun w => w ▸ (ordered_tree d).2⟩

theorem four_points (P : Fin 3 ↪ Plane) :
    let d := edgeLengths P ∘ Tuple.sort (edgeLengths P)
    IsLeast (wireSingle P true 4 0 1 0) (2*(d 0+d 1)) :=
  (four_points_by_length P _ (Tuple.monotone_sort _)).1

end
end ATG.FiniteSupplement
