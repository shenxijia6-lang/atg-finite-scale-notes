import ATG.ComplexEstimate

/-! Endpoints of the G=0 relaxation and of the hull convention. -/
namespace ATG
open Real Finset
noncomputable section

theorem add_reader_inside {S : Set Plane} {p : Plane} (h : p ∈ convexHull ℝ S) :
    convexHull ℝ (insert p S) = convexHull ℝ S ∧
    ∀ d : ℕ, semi (convexHull ℝ (insert p S)) * B d = semi (convexHull ℝ S) * B d := by
  have e : convexHull ℝ (insert p S) = convexHull ℝ S := by
    apply le_antisymm
    · exact convexHull_min (Set.insert_subset h (subset_convexHull ℝ S)) (convex_convexHull _ _)
    · exact convexHull_mono (Set.subset_insert _ _)
  exact ⟨e,by rw [e]; simp⟩

variable {a h ε : ℝ} {N m b q : ℕ}

def complexMin (a h : ℝ) (N m : ℕ) (ε : ℝ) := sInf (complexPrices a h N m ε)

theorem grid_free_min (ha : 0 < a) (hb : a < 1) (hn : 1 ≤ N) (hm : 1 ≤ m)
    (he : 0 ≤ ε) (hs : ε < 1) (h : ℝ) :
    IsLeast (complexPrices a h N m ε) (complexMin a h N m ε) ∧
    ∀ b q, complexMin a h N m ε ≤ F3 a true N m b q ε h := by
  classical
  let D := complexPrices a h N m ε
  have old (b q : ℕ) : F3 a true N m b q ε h ∈ D :=
    grid_free_superset a h N m b q ε (F3_min ha hb hn hm he hs h).1
  let U := F3 a true N m 0 1 ε h
  obtain ⟨S,c⟩ := finite_costs ha hb h U
  have bound : ∀ T ∈ D, T ≤ U → T ∈ S := by
    rintro T ⟨k,hk,t,_,⟨i,rfl⟩,_⟩ e
    exact c _ _ _ (t i).pos.1 (t i).pos.2.1 (t i).pos.2.2 e
  let A := S.filter (· ∈ D)
  have hU : U ∈ A := mem_filter.mpr ⟨bound U (old _ _) le_rfl,old _ _⟩
  obtain ⟨T,hT,w⟩ := exists_min_image A id ⟨U,hU⟩
  have min : IsLeast D T := by
    refine ⟨(mem_filter.mp hT).2,?_⟩
    intro t ht
    rcases le_total t U with u|u
    · exact w t (mem_filter.mpr ⟨bound t ht u,ht⟩)
    · exact (w U hU).trans u
  change IsLeast D (sInf D) ∧ ∀ b q, sInf D ≤ F3 a true N m b q ε h
  rw [min.csInf_eq]
  exact ⟨min,fun b q => min.2 (old b q)⟩

theorem complex_min81 (ha : 0 < a) (hb : a < 1) (hn : 1 ≤ N) (hm : 1 ≤ m)
    (he : 0 ≤ ε) (hs : ε < 1) (ht : 0 < theta (alpha ε) 0) (P : PlaneSpectrum a h)
    (external : Comparison81Complex P N) :
    Delta a h*(B N-B m) - loss a h N (alpha ε) 0 ≤ complexMin a h N m ε :=
  complex_bound81 ha hb hn hs ht P external (grid_free_min ha hb hn hm he hs h).1.1

theorem complex_min83 (ha : 0 < a) (hb : a < 1) (hn : 1 ≤ N) (hm : 1 ≤ m)
    (he : 0 ≤ ε) (hs : ε < 1) (P : PlaneSpectrum a h) (external : Comparison83 P N) :
    Delta a h*bits ((1-ε^2)*N/m) ≤ complexMin a h N m ε :=
  complex_bound83 hn he hs P external (grid_free_min ha hb hn hm he hs h).1.1
