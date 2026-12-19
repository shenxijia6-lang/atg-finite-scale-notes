import ATG.SignedSeries
import ATG.Capacity

/-!
The reduction (5) with arbitrary complex coefficients, heterogeneous
positive line widths, and arithmetic hypotheses only on the total output.
-/
namespace ATG
open Finset Matrix
noncomputable section

def capacity (x y z : ℕ) : ℕ :=
  (range (min x z + 1)).inf' (by simp) (fun j => (x-j)*(z-j)+j*y)

theorem capacity_test {x y z j : ℕ} (hx : j ≤ x) (hz : j ≤ z) :
    capacity x y z ≤ (x-j)*(z-j)+j*y := by
  unfold capacity
  exact inf'_le _ (mem_range.mpr (Nat.lt_succ_of_le (le_min hx hz)))

theorem capacity_attained (x y z : ℕ) :
    ∃ j, j ≤ x ∧ j ≤ z ∧ capacity x y z = (x-j)*(z-j)+j*y := by
  obtain ⟨j,h,e⟩ := exists_mem_eq_inf' (show (range (min x z + 1)).Nonempty by simp)
    (fun j => (x-j)*(z-j)+j*y)
  have t := le_min_iff.mp (Nat.le_of_lt_succ (mem_range.mp h))
  exact ⟨j,t.1,t.2,e⟩

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] {x y z : E → ℕ}

abbrev IndependentLabels (I : Type) (x y z j : E → ℕ) :=
  I ⊕ I ⊕ (Σ i, Free (x i) (y i) (z i) (j i))

theorem chart_bound {K : Type} [Field K] [Algebra ℂ K]
    (t : ∀ i, Tri I (x i) (y i) (z i))
    {T : I → I → I → ℤ} (ht : ModDiag T)
    (total : ∀ a b c, (T a b c : ℂ) = ∑ i, (t i).value a b c)
    (j : E → ℕ) (hx : ∀ i, j i ≤ x i) (hz : ∀ i, j i ≤ z i)
    {w : IndependentLabels I x y z j → K} (hw : AlgebraicIndependent ℂ w) :
    Fintype.card I ≤ ∑ i, ((x i-j i)*(z i-j i)+j i*y i) := by
  let u := fun a : I => w (.inl a)
  let v := fun b : I => w (.inr (.inl b))
  let label := fun (i : E) (d : Free (x i) (y i) (z i) (j i)) =>
    (Sum.inr (Sum.inr (Sigma.mk i d)) : IndependentLabels I x y z j)
  have inj (i : E) : Function.Injective (label i) :=
    Sum.inr_injective.comp (Sum.inr_injective.comp sigma_mk_injective)
  choose A B ab free using fun i => zero_chart (hx i) (hz i) (hw.comp (label i) (inj i))
  let vals : Variables I x y z → K :=
    Sum.elim u (Sum.elim v (fun p =>
      Sum.elim (fun a => A p.1 a.1 a.2) (fun b => B p.1 b.1 b.2) p.2))
  have zero (i : E) : matrixA vals i * matrixB vals i = 0 := ab i
  have retained : ∀ d, w d ∈ Set.range vals := by
    rintro (a|b|⟨i,d⟩)
    · exact ⟨.inl a,rfl⟩
    · exact ⟨.inr (.inl b),rfl⟩
    · rcases free i d with ⟨a,b,e⟩|⟨a,b,e⟩
      · exact ⟨.inr (.inr ⟨i,.inl (a,b)⟩),e⟩
      · exact ⟨.inr (.inr ⟨i,.inr (a,b)⟩),e⟩
  apply quotient_budget t ht total vals zero hw retained
  have cards := sum_congr (s₁ := univ) (s₂ := univ) rfl
    (fun i _ => free_count (hx i) (hz i) (y i))
  rw [sum_add_distrib] at cards
  simp only [IndependentLabels, Free, Slots, Fintype.card_sum,Fintype.card_sigma] at cards ⊢
  omega

theorem filtered_capacity_budget (t : ∀ i, Tri I (x i) (y i) (z i))
    {T : I → I → I → ℤ} (ht : ModDiag T)
    (total : ∀ a b c, (T a b c : ℂ) = ∑ i, (t i).value a b c) :
    Fintype.card I ≤ ∑ i, capacity (x i) (y i) (z i) := by
  choose j hx hz hj using fun i => capacity_attained (x i) (y i) (z i)
  simp only [hj]
  exact chart_bound t ht total j hx hz (independent_coord _)

/-- The three displayed bounds in the original variable s, with j chosen
separately for each member of the family. -/
theorem capacity_series (t : ∀ i, Tri I (x i) (y i) (z i))
    {T : I → I → I → ℤ} (ht : ModDiag T)
    (total : ∀ a b c, (T a b c : ℂ) = ∑ i, (t i).value a b c)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    let A := ∑ i, capacity (x i) (y i) (z i)
    let R := Fintype.card I
    (1-s)^((A:ℤ)-2*R) ≤ gradeSeries (outIdeal T) s ∧
    gradeSeries (outIdeal T) s ≤ ((1+s)/(1-s))^R ∧
    (1-s)^((A:ℤ)-R) ≤ (1+s)^R := by
  choose j hx hz hj using fun i => capacity_attained (x i) (y i) (z i)
  have e : (∑ i, capacity (x i) (y i) (z i)) = penaltySum x y z j :=
    sum_congr rfl (fun i _ => hj i)
  rw [e]
  have lower := graded_signed_lower t total hx hz hs hs'
  have upper := graded_upper I ht hs hs'
  exact ⟨lower,upper,signed_compare hs' lower upper⟩

theorem capacity_budget (t : ∀ i, Tri I (x i) (y i) (z i))
    {T : I → I → I → ℤ} (ht : ModDiag T)
    (total : ∀ a b c, (T a b c : ℂ) = ∑ i, (t i).value a b c) :
    Fintype.card I ≤ ∑ i, capacity (x i) (y i) (z i) :=
  signed_budget (fun _ hs hs' => (capacity_series t ht total hs hs').2.2)

theorem capacity_single {X Y Z : ℕ} (t : Tri I X Y Z)
    {T : I → I → I → ℤ} (ht : ModDiag T)
    (total : ∀ a b c, (T a b c : ℂ) = t.value a b c)
    (hi : 0 < Fintype.card I) (hx : 0 < X) (hy : 0 < Y) (hz : 0 < Z) :
    Cap (Fintype.card I) X Y Z := by
  have w : Fintype.card I ≤ capacity X Y Z := by
    simpa using capacity_budget (x := fun _ : Unit => X) (y := fun _ => Y)
      (z := fun _ => Z) (fun _ => t) ht (by simpa using total)
  exact ⟨hi,hx,hy,hz,fun _ a b => w.trans (capacity_test a b)⟩
