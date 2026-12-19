import ATG.ProductComparison

/-! Applying the common geometric bound exactly as stated in 8.1.
For a single common label choose the third reader as center. -/
namespace ATG
open Finset Real
noncomputable section

variable {a : ℝ} (ha : 0 < a) (hb : a < 1) (h : ℝ) {N : ℕ} (hn : 1 ≤ N)

def trianglePlacement (ha : 0 < a) (hb : a < 1) (h : ℝ) : Fin 3 ↪ Plane where
  toFun := ![(0,0),(1,0),(a,h)]
  inj' := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [ha.ne',ha.ne,hb.ne,Ne.symm hb.ne]

def triangleLabel {N : ℕ} (hn : 1 ≤ N) : LabelFamily (Fin 3) where
  count := 1
  d _ := N
  pos _ := hn
  readers _ := univ
  used _ := univ_nonempty

theorem trianglePlacement_range : Set.range (trianglePlacement ha hb h) = triple 1 a h := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp [trianglePlacement,triple,base]
  · rintro (e|e|e)
    · exact ⟨2,e.symm⟩
    · exact ⟨0,e.symm⟩
    · exact ⟨1,e.symm⟩

theorem triangle_power_weight (n : ℕ) :
    (triangleLabel hn).powerWeight (trianglePlacement ha hb h) n =
      n * (Delta a h * B N) := by
  rw [LabelFamily.power_weight]
  simp [LabelFamily.weight,LabelFamily.weights,triangleLabel,trianglePlacement_range,
    triangle_semi ha hb,Delta]

theorem triangle_center_cost (o : Plane) :
    (triangleLabel hn).starCost (trianglePlacement ha hb h) 1 o = centerBill a h N o := by
  have rev (x : Plane) : length o x = length x o := by rw [length_dist,length_dist,dist_comm]
  rw [LabelFamily.starCost,triangle_power_weight,Fin.sum_univ_one,Nat.cast_one,one_mul]
  change (∑ _i : Fin 1, B N * ∑ k : Fin 3, length o (trianglePlacement ha hb h k)) -
    Delta a h * B N = _
  rw [Fin.sum_univ_one,Fin.sum_univ_three]
  change B N*(length o (0,0) + length o (1,0) + length o (a,h)) - Delta a h*B N = _
  rw [rev,rev,rev]
  simp only [length,sub_zero,centerBill]

theorem comparison81_center {b q : ℕ} (F : SiteSpectrum (trianglePlacement ha hb h))
    (A : ProductError (triangleLabel hn) 1 b q)
    (ext : Comparison81Product F A) (hq : 1 ≤ q)
    (ht : 0 < theta (alpha A.rel) (beta b q)) :
    productExcess F (triangleLabel hn) 1 A.L ≤ delta a h * B N ∧
    productExcess F (triangleLabel hn) 1 A.G ≤ delta a h * B N := by
  obtain ⟨_,χ,hχ,l,g⟩ := ext hq (A.nonzero hq (A.rel_small ht)) ht
  have c : χ ≤ (triangleLabel hn).starCost (trianglePlacement ha hb h) 1 (a,h) :=
    hχ.2 (Set.mem_range_self _)
  rw [triangle_center_cost,center_at_C] at c
  exact ⟨l.trans c,g.trans c⟩
