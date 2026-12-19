import ATG.GridWitness
import ATG.CutRank

/-! One retained alphabet, three prefix ranks and two grouped restrictions. -/
namespace ATG
noncomputable section
variable {N R a b c p q r Q : ℕ} {ε : ℝ} {noG : Bool}

def Maps4.groupLeft (t : Maps4 N a b c p q r) (f : Fin R ↪ Fin N) :
    Maps3 R a (b*q) (p*r) :=
  (t.rows.groupLeft.restrict f).maps

def Maps4.groupRight (t : Maps4 N a b c p q r) (f : Fin R ↪ Fin N) :
    Maps3 R (b*p) c (q*r) :=
  (t.rows.groupRight.restrict f).maps

theorem Maps4.group_values (t : Maps4 N a b c p q r) (f : Fin R ↪ Fin N)
    (i j k : Fin R) :
    coeff3 R (t.groupLeft f).output (i,j,k) = coeff4 N t.output (f i,f k,f j,f j) ∧
    coeff3 R (t.groupRight f).output (i,j,k) = coeff4 N t.output (f i,f i,f k,f j) := by
  simp only [Maps3.coeff,Maps4.coeff,groupLeft,groupRight,Tri.maps_rows,Tri.array,
    Quad.array,Tri.restrict,Tri.value,Function.comp_apply]
  exact ⟨t.rows.left_value _ _ _,t.rows.right_value _ _ _⟩

def integralTriple {x y z : ℕ} (g : Maps3 R x y z) :=
  ∃ T : Cube R → ℤ, (∀ i, coeff3 R g.output i = (T i:ℂ)) ∧
    (∀ i, T i ≡ diagonal3 R i [ZMOD 2])

theorem integralTriple.capacity_le {x y z : ℕ} {g : Maps3 R x y z} (h : integralTriple g) :
    R ≤ capacity x y z := by
  obtain ⟨T,ht,hmod⟩ := h
  simpa using tensor_budget (x := fun _ => x) (y := fun _ => y) (z := fun _ => z)
    (fun _ : Fin 1 => g) (T := T) (by simpa using ht) hmod

theorem Maps4.same_labels (t : Maps4 N a b c p q r) (hQ : 1 ≤ Q) (he : 0 ≤ ε)
    (h : Admissible (coeff4 N) (shared4 N) t.output 0 Q ε noG) :
    let R := retain N 0 ε
    ∃ f : Fin R ↪ Fin N,
      let W := restrict4 f (coeff4 N t.output)
      (∀ w : Hyper R, ∃ m : ℤ, (m : ℂ) = W w ∧ m ≡ diagonal4 R w [ZMOD 2]) ∧
      (R ≤ (firstCut W).rank ∧ (firstCut W).rank ≤ a*(p*r)) ∧
      (R ≤ (middleCut W).rank ∧ (middleCut W).rank ≤ (b*p)*(q*r)) ∧
      (R ≤ (lastCut W).rank ∧ (lastCut W).rank ≤ c*(q*r)) ∧
      integralTriple (t.groupLeft f) ∧ integralTriple (t.groupRight f) ∧
      R ≤ capacity a (b*q) (p*r) ∧ R ≤ capacity (b*p) c (q*r) := by
  intro R
  obtain ⟨f,hf,h₁,h₂,h₃⟩ := t.prefix_ranks hQ he h
  choose T eq d using hf
  have left : integralTriple (t.groupLeft f) := by
    refine ⟨fun w => T (w.1,w.2.2,w.2.1,w.2.1),?_,?_⟩
    · rintro ⟨i,j,k⟩
      exact (t.group_values f i j k).1.trans (eq (i,k,j,j)).symm
    · rintro ⟨i,j,k⟩
      simpa [diagonal4,diagonal3,diag3,eq_comm] using d (i,k,j,j)
  have right : integralTriple (t.groupRight f) := by
    refine ⟨fun w => T (w.1,w.1,w.2.2,w.2.1),?_,?_⟩
    · rintro ⟨i,j,k⟩
      exact (t.group_values f i j k).2.trans (eq (i,i,k,j)).symm
    · rintro ⟨i,j,k⟩
      simpa [diagonal4,diagonal3,diag3,eq_comm] using d (i,i,k,j)
  exact ⟨f,fun w => ⟨T w, eq w, d w⟩,⟨h₁.1,h₁.2.1.trans h₁.2.2⟩,⟨h₂.1,h₂.2.1.trans h₂.2.2⟩,
    ⟨h₃.1,h₃.2.1.trans h₃.2.2⟩,left,right,left.capacity_le,right.capacity_le⟩
