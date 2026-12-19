import ATG.CutRank

/-! The independent-index model in the deleted example. Each label may have
any nonempty set of readers. The sum ranges over all assignments. -/
namespace ATG
open TensorProduct Finset
open scoped Classical
noncomputable section

variable {I : Type} (d : I → ℕ) (A B C : I → Prop)

abbrev ReadAt := (i : {i // A i}) → Fin (d i)
abbrev Assignment (d : I → ℕ) := (i : I) → Fin (d i)
abbrev Crosses (A B C : I → Prop) := fun i => A i ∧ (B i ∨ C i)

def readAt (t : Assignment d) : ReadAt d A := fun i => t i

def agrees (x : ReadAt d A) (y : ReadAt d B) : Prop :=
  ∀ i (h : A i) (k : B i), x ⟨i,h⟩ = y ⟨i,k⟩

def leftKey (x : ReadAt d A) : ReadAt d (Crosses A B C) :=
  fun i => x ⟨i,i.property.1⟩

def rightKey (y : ReadAt d B) (z : ReadAt d C) : ReadAt d (Crosses A B C) :=
  fun i => if h : B i then y ⟨i,h⟩ else z ⟨i,i.property.2.resolve_left h⟩

def extendAt (hd : ∀ i, 0 < d i) (x : ReadAt d A) : Assignment d :=
  fun i => if h : A i then x ⟨i,h⟩ else ⟨0,hd i⟩

theorem keys_agree (x : ReadAt d A) (y : ReadAt d B) (z : ReadAt d C)
    (h : agrees d B C y z) :
    leftKey d A B C x = rightKey d A B C y z ↔
      agrees d A B x y ∧ agrees d A C x z := by
  constructor
  · intro e
    constructor
    · intro i ha hb
      have k := congrFun e ⟨i,ha,Or.inl hb⟩
      simpa [leftKey,rightKey,hb] using k
    · intro i ha hc
      have k := congrFun e ⟨i,ha,Or.inr hc⟩
      by_cases hb : B i
      · rw [← h i hb hc]
        simpa [leftKey,rightKey,hb] using k
      · simpa [leftKey,rightKey,hb] using k
  · rintro ⟨u,v⟩
    funext i
    unfold leftKey rightKey
    split
    · exact u _ _ _
    · exact v _ _ _

theorem glue_readers (cover : ∀ i, A i ∨ B i ∨ C i)
    (x : ReadAt d A) (y : ReadAt d B) (z : ReadAt d C)
    (ab : agrees d A B x y) (ac : agrees d A C x z) (bc : agrees d B C y z) :
    ∃! t : Assignment d, x = readAt d A t ∧ y = readAt d B t ∧ z = readAt d C t := by
  let t : Assignment d := fun i => if h : A i then x ⟨i,h⟩ else
    if k : B i then y ⟨i,k⟩ else z ⟨i,((cover i).resolve_left h).resolve_left k⟩
  have u : x = readAt d A t := by
    funext i
    simp [readAt,t,i.property]
  have v : y = readAt d B t := by
    funext i
    by_cases h : A i
    · simpa [readAt,t,h] using (ab i h i.property).symm
    · simp [readAt,t,h,i.property]
  have w : z = readAt d C t := by
    funext i
    by_cases h : A i
    · simpa [readAt,t,h] using (ac i h i.property).symm
    by_cases k : B i
    · simpa [readAt,t,h,k] using (bc i k i.property).symm
    simp [readAt,t,h,k]
  refine ⟨t,⟨u,v,w⟩,?_⟩
  rintro t' ⟨u',v',w'⟩
  funext i
  rcases cover i with h|h|h
  · exact congrFun (u'.symm.trans u) ⟨i,h⟩
  · exact congrFun (v'.symm.trans v) ⟨i,h⟩
  · exact congrFun (w'.symm.trans w) ⟨i,h⟩

variable [Fintype I]

def independentProduct : Tensor3 (ReadAt d A) (ReadAt d B) (ReadAt d C) :=
  ∑ t : Assignment d,
    (basisVec (readAt d A t) ⊗ₜ[ℂ] basisVec (readAt d B t)) ⊗ₜ[ℂ] basisVec (readAt d C t)

def singletonCut (T : Tensor3 (ReadAt d A) (ReadAt d B) (ReadAt d C)) :
    Matrix (ReadAt d A) (ReadAt d B × ReadAt d C) ℂ :=
  Matrix.of fun x yz => coordinates3 _ _ _ T (x,yz)

theorem independent_coeff (cover : ∀ i, A i ∨ B i ∨ C i)
    (x : ReadAt d A) (y : ReadAt d B) (z : ReadAt d C) :
    singletonCut d A B C (independentProduct d A B C) x (y,z) =
      if agrees d B C y z ∧ agrees d A B x y ∧ agrees d A C x z then 1 else 0 := by
  simp only [singletonCut,Matrix.of_apply,independentProduct,map_sum,Finset.sum_apply,
    coordinates3_pure,basis_apply]
  split
  · next h =>
      obtain ⟨t,⟨u,v,w⟩,uniq⟩ := glue_readers d A B C cover x y z h.2.1 h.2.2 h.1
      rw [sum_eq_single t]
      · simp [u,v,w]
      · intro s _ hs
        split_ifs with a b c <;> first | exact (hs (uniq s ⟨a,b,c⟩)).elim | simp
      · simp
  · next h =>
      apply sum_eq_zero
      intro s _
      split_ifs with a b c <;> simp
      subst x y z
      exact (h ⟨fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl⟩).elim

def cutProduct := ∏ i : {i // Crosses A B C i}, d i

theorem independent_rank (hd : ∀ i, 0 < d i) (cover : ∀ i, A i ∨ B i ∨ C i) :
    (singletonCut d A B C (independentProduct d A B C)).rank = cutProduct d A B C := by
  have e : Fintype.card (ReadAt d (Crosses A B C)) = cutProduct d A B C := by
    simp [ReadAt,Fintype.card_pi,cutProduct]
  rw [← e]
  apply matching_rank _ (leftKey d A B C) (fun yz => rightKey d A B C yz.1 yz.2)
    (fun _ => True) (fun yz => agrees d B C yz.1 yz.2)
  · rintro x ⟨y,z⟩
    rw [independent_coeff _ _ _ _ cover]
    by_cases h : agrees d B C y z
    · simp only [true_and,h,keys_agree d A B C x y z h]
    · simp [h]
  · intro v
    let t := extendAt d (Crosses A B C) hd v
    refine ⟨readAt d A t,trivial,?_⟩
    funext i
    simp [leftKey,readAt,t,extendAt]
    rw [dif_pos i.property]
  · intro v
    let t := extendAt d (Crosses A B C) hd v
    refine ⟨(readAt d B t,readAt d C t),fun _ _ _ => rfl,?_⟩
    funext i
    simp [rightKey,readAt,t,extendAt]
    rw [dif_pos i.property]

theorem label_divides_rank (hd : ∀ i, 0 < d i) (cover : ∀ i, A i ∨ B i ∨ C i)
    (i : I) (hi : Crosses A B C i) :
    d i ∣ (singletonCut d A B C (independentProduct d A B C)).rank := by
  rw [independent_rank d A B C hd cover]
  exact dvd_prod_of_mem (fun j : {i // Crosses A B C i} => d j) (mem_univ ⟨i,hi⟩)

theorem impossible_232 (hd : ∀ i, 0 < d i) (cover : ∀ i, A i ∨ B i ∨ C i) :
    ¬ ((singletonCut d A B C (independentProduct d A B C)).rank = 2 ∧
      (singletonCut d B A C (independentProduct d B A C)).rank = 3 ∧
      (singletonCut d C B A (independentProduct d C B A)).rank = 2) := by
  rintro ⟨ha,hb,hc⟩
  have cb : ∀ i, B i ∨ A i ∨ C i := fun i => by specialize cover i; tauto
  have cc : ∀ i, C i ∨ B i ∨ A i := fun i => by specialize cover i; tauto
  have h : cutProduct d B A C = 1 := by
    apply prod_eq_one
    rintro ⟨i,hbi,hi⟩ _
    have d3 : d i ∣ 3 := hb ▸ label_divides_rank d B A C hd cb i ⟨hbi,hi⟩
    have d2 : d i ∣ 2 := by
      rcases hi with h|h
      · rw [← ha]; exact label_divides_rank d A B C hd cover i ⟨h,.inl hbi⟩
      · rw [← hc]; exact label_divides_rank d C B A hd cc i ⟨h,.inl hbi⟩
    exact Nat.eq_one_of_dvd_one (Nat.dvd_sub d3 d2)
  rw [independent_rank d B A C hd cb,h] at hb
  contradiction

def cuts3 {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (T : X × Y × Z → ℂ) : ℕ × ℕ × ℕ :=
  ((Matrix.of (fun (x : X) (v : Y × Z) => T (x,v))).rank,
   (Matrix.of (fun (y : Y) (v : X × Z) => T (v.1,y,v.2))).rank,
   (Matrix.of (fun (z : Z) (v : Y × X) => T (v.2,v.1,z))).rank)

theorem independent_cuts :
    cuts3 (coordinates3 _ _ _ (independentProduct d A B C)) =
    ((singletonCut d A B C (independentProduct d A B C)).rank,
     (singletonCut d B A C (independentProduct d B A C)).rank,
     (singletonCut d C B A (independentProduct d C B A)).rank) := by
  unfold cuts3 singletonCut
  simp only [Prod.mk.injEq]
  refine ⟨trivial,?_,?_⟩
  · congr 1
    ext y v
    obtain ⟨x,z⟩ := v
    simp only [Matrix.of_apply,independentProduct,map_sum,Finset.sum_apply,coordinates3_pure]
    apply sum_congr rfl; intro t _
    ring
  · congr 1
    ext z v
    obtain ⟨y,x⟩ := v
    simp only [Matrix.of_apply,independentProduct,map_sum,Finset.sum_apply,coordinates3_pure]
    apply sum_congr rfl; intro t _
    ring

theorem independent_not_232 (hd : ∀ i, 0 < d i) (cover : ∀ i, A i ∨ B i ∨ C i) :
    cuts3 (coordinates3 _ _ _ (independentProduct d A B C)) ≠ (2,3,2) := by
  rw [independent_cuts]
  simpa only [ne_eq,Prod.mk.injEq] using impossible_232 d A B C hd cover
