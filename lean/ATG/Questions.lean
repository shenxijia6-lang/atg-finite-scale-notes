import ATG.CandidateChecks
import ATG.PriceDomains
import ATG.HalfRate

/-! The four remaining questions are propositions. The manuscript
contains partial results and implications, and makes no assertions
of their truth. -/
namespace ATG
open Real Finset Filter Topology TensorProduct
noncomputable section

def exactF (a h : ℝ) (N m : ℕ) := sInf (exactPrices3 a h N m)

theorem exactF_eq (a h : ℝ) (N m b q : ℕ) :
    F3 a true N m b q 0 h = exactF a h N m := by rw [F3,exactF,exact_domain3]

def endpointQuestion : Prop :=
  ∀ᶠ h in 𝓝[>] (0:ℝ), exactF ((1/10)*h) h 4 1 =
    2*(side ((1/10)*h) h + side (1-(1/10)*h) h)

theorem endpoint_consequence (ex : ∃ t : Maps3 4 3 2 2, t.output = shared3 4) :
    ¬ endpointQuestion := by
  intro h
  obtain ⟨u,e,l⟩ := (h.and (endpoint_if_exact 1 ex)).exists
  rw [exactF_eq,e] at l
  exact lt_irrefl _ l

def diagonalPart {N : ℕ} (S : Finset (Fin N)) : Out3 N :=
  ∑ j ∈ S, (basisVec j ⊗ₜ[ℂ] basisVec j) ⊗ₜ[ℂ] basisVec j

def outputPartition {m K : ℕ} (T : Fin m → Out3 (m*K)) :=
  ∃ I : Fin m → Finset (Fin (m*K)), (∀ i, (I i).card = K) ∧
    (∀ j, ∃! i, j ∈ I i) ∧ ∀ i, T i = diagonalPart (I i)

def rigidityQuestion : Prop :=
  ∀ m K : ℕ, 2 ≤ m → 2 ≤ K → ∀ t : Fin m → Term (m*K),
    (∑ i, (t i).maps.output) = shared3 (m*K) →
    (∀ i, (t i).cost (1/2) 0 ≤ B K) → outputPartition (K := K) (fun i => (t i).maps.output)

theorem diagonalPart_coord {N : ℕ} (S : Finset (Fin N)) (i j k : Fin N) :
    coeff3 N (diagonalPart S) (i,j,k) = if i ∈ S ∧ i = k ∧ j = k then 1 else 0 := by
  rw [diagonalPart,map_sum,Finset.sum_apply]
  by_cases h : k ∈ S
  · rw [sum_eq_single_of_mem k h]
    · simp only [coeff3_pure,basis_apply]
      by_cases e : i = k
      · subst i; simp [h]
      · simp [e]
    · intro l _ ne
      simp [coeff3_pure,basis_apply,Ne.symm ne]
  · rw [if_neg (by rintro ⟨u,rfl,_⟩; exact h u)]
    apply sum_eq_zero
    intro l hl
    have ne : k ≠ l := fun e => h (e.symm ▸ hl)
    simp [coeff3_pure,basis_apply,ne]

theorem rigidity_witness {m K : ℕ} (hm : 2 ≤ m) (hK : 2 ≤ K) :
    exactF (1/2) 0 (m*K) m = B K ∧
      ∃ t : Fin m → Term (m*K), (∑ i, (t i).maps.output) = shared3 (m*K) ∧
        (∀ i, (t i).cost (1/2) 0 = B K) ∧ outputPartition (K := K) (fun i => (t i).maps.output) := by
  obtain ⟨f,card,t,total,c,e⟩ := equal_block_witness m K
  refine ⟨(exactF_eq _ _ _ _ 0 1).symm.trans (collinear_exact hm hK le_rfl),
    fun i => ⟨K,K,1,by omega,t i⟩,total,fun _ => c,fun i => univ.filter fun j => f j = i,
    card,?_,?_⟩
  · intro j
    exact ⟨f j,by simp,fun i hi => (mem_filter.mp hi).2.symm⟩
  · intro i
    change (t i).output = _
    apply coeff3_inj
    funext w
    obtain ⟨j,k,l⟩ := w
    simp [e,diagonalPart_coord]

def halfUnitQuestion : Prop :=
  B 3 ≤ F3 (1/2) false 3 1 1 1 (halfBudget 3) 0

def matchingQuestion : Prop :=
  Tendsto (fun n : ℕ => (exactF (1/2) (halfHeight n) (2^n) 1 - B (2^n)) /
    (halfDelta n*B (2^n))) atTop (𝓝 (3/2))

theorem matching_iff (q : ℕ) :
    matchingQuestion ↔ Tendsto (halfRatio q) atTop (𝓝 (3/2)) := by
  unfold matchingQuestion halfRatio
  simp only [exactF_eq]

theorem single_price_iff {a C h ε : ℝ} {b q N : ℕ} {noG : Bool}
    (ha : 0 < a) (hb : a < 1) (hn : 0 < N) (he : 0 ≤ ε) (hs : ε < 1) :
    C ≤ F3 a noG N 1 b q ε h ↔
      ∀ t : Term N, Admissible (coeff3 N) (shared3 N) t.maps.output b q ε noG →
        C ≤ t.cost a h := by
  have m := F3_min (noG := noG) (b := b) (q := q) ha hb hn (le_refl 1) he hs h
  constructor
  · intro top t ht
    apply top.trans (m.2 _)
    exact ⟨1,le_rfl,fun _ => t,by simpa using ht,⟨⟨0,rfl⟩,by simp [upperBounds]⟩⟩
  · intro u
    obtain ⟨k,hk,t,ht,⟨i,hi⟩,_⟩ := m.1
    have e : k = 1 := by have := i.isLt; omega
    subst k
    have eq : i = 0 := Subsingleton.elim _ _
    subst i
    exact (u _ (by simpa using ht : Admissible (coeff3 N) (shared3 N) (t 0).maps.output
      b q ε noG)).trans_eq hi

theorem half_unit_iff :
    halfUnitQuestion ↔
      ∀ (t : Term 3) (G L : Out3 3), shared3 3 = t.maps.output + G + L →
        (∀ i, ∃ u : ℤ, coeff3 3 t.maps.output i = (u:ℂ)/2) →
        (∀ i, ∃ g : ℤ, coeff3 3 G i = (2:ℂ)*g) →
        frob (coeff3 3) L ≤ 1/2 → B 3 ≤ t.cost (1/2) 0 := by
  obtain ⟨he,hs,h,_,_⟩ := half_budget (show 1 ≤ 3 by decide)
  rw [halfUnitQuestion,single_price_iff (by norm_num) (by norm_num) (by decide) he hs]
  simp only [Admissible,pow_one,(show frob (coeff3 3) (shared3 3) = √(↑(3:ℕ)) from tensor_norm3 3),h,Bool.false_eq_true,false_implies,true_and]
  exact ⟨fun l t G L s g e h => l t ⟨G,L,s,g,e,h⟩,
    fun l t ⟨G,L,s,g,e,h⟩ => l t G L s g e h⟩
