import ATG.TensorFour
import ATG.TensorThree

/-! Matrix ranks of the three prefix flattenings, in the bases of the actual tensor products. -/
namespace ATG
open TensorProduct Finset
noncomputable section

theorem matching_rank {I X Y : Type} [Fintype I] [Fintype Y] [DecidableEq I]
    (M : Matrix X Y ℂ) (f : X → I) (g : Y → I)
    (L : X → Prop) (R : Y → Prop) [DecidablePred L] [DecidablePred R]
    (entry : ∀ x y, M x y = if L x ∧ R y ∧ f x = g y then 1 else 0)
    (l : ∀ i, ∃ x, L x ∧ f x = i) (r : ∀ i, ∃ y, R y ∧ g y = i) :
    M.rank = Fintype.card I := by
  apply le_antisymm
  · let A : Matrix X I ℂ := Matrix.of fun x i => if L x ∧ f x = i then 1 else 0
    let B : Matrix I Y ℂ := Matrix.of fun i y => if R y ∧ i = g y then 1 else 0
    have fac : M = A * B := by
      ext x y
      rw [entry,Matrix.mul_apply,sum_eq_single (f x)]
      · simp only [A,B,Matrix.of_apply,and_true]
        split_ifs <;> simp_all
      · intro i _ hi
        simp [A,Ne.symm hi]
      · simp
    rw [fac]
    exact (Matrix.rank_mul_le_left _ _).trans A.rank_le_card_width
  · choose x hx fx using l
    choose y hy gy using r
    have e : M.submatrix x y = 1 := by
      ext i j
      simp [Matrix.submatrix_apply,entry,hx,hy,fx,gy,Matrix.one_apply]
    have h := M.rank_submatrix_le x y
    rwa [e,Matrix.rank_one] at h

variable {A B C D : Type} [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq B] [DecidableEq C] [DecidableEq D]

def coordinates3 (A B C : Type) [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C] :
    Tensor3 A B C →ₗ[ℂ] (A × B × C → ℂ) where
  toFun t p := piScalarRight ℂ ℂ (Vec A) B
    (piScalarRight ℂ ℂ _ C t p.2.2) p.2.1 p.1
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

def coordinates4 (A B C D : Type) [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq B] [DecidableEq C] [DecidableEq D] :
    Tensor4 A B C D →ₗ[ℂ] (A × B × C × D → ℂ) where
  toFun t p := coordinates3 A B C (piScalarRight ℂ ℂ _ D t p.2.2.2) (p.1,p.2.1,p.2.2.1)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem coordinates3_pure (w : Vec A) (x : Vec B) (y : Vec C) (i : A) (j : B) (k : C) :
    coordinates3 A B C ((w ⊗ₜ[ℂ] x) ⊗ₜ[ℂ] y) (i,j,k) = w i * x j * y k := by
  simp [coordinates3,piScalarRight_apply,piScalarRightHom_tmul]
  ring

theorem coordinates4_pure (w : Vec A) (x : Vec B) (y : Vec C) (z : Vec D)
    (i : A) (j : B) (k : C) (l : D) :
    coordinates4 A B C D (((w ⊗ₜ[ℂ] x) ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) (i,j,k,l) =
      w i * x j * y k * z l := by
  simp [coordinates4,coordinates3_pure,piScalarRight_apply,piScalarRightHom_tmul]
  ring

def firstCut (T : A × B × C × D → ℂ) : Matrix A (B × C × D) ℂ :=
  Matrix.of (fun x y => T (x,y))

def middleCut (T : A × B × C × D → ℂ) : Matrix (A × B) (C × D) ℂ :=
  Matrix.of (fun x y => T (x.1,x.2,y))

def lastCut (T : A × B × C × D → ℂ) : Matrix (A × B × C) D ℂ :=
  Matrix.of (fun x y => T (x.1,x.2.1,x.2.2,y))

variable {a b c p q r : ℕ}

theorem wires4_coord (w : Triple a p r) (x : Triple a b q) (y : Triple p b c)
    (z : Triple r q c) :
    coordinates4 _ _ _ _ (wires4 a b c p q r) (w,x,y,z) =
      if w.1 = x.1 ∧ w.2.1 = y.1 ∧ w.2.2 = z.1 ∧ x.2.1 = y.2.1 ∧
        x.2.2 = z.2.1 ∧ y.2.2 = z.2.2 then 1 else 0 := by
  obtain ⟨i₀,d₀,m₀⟩ := w
  obtain ⟨i₁,j₀,l₀⟩ := x
  obtain ⟨d₁,j₁,k₀⟩ := y
  obtain ⟨m₁,l₁,k₁⟩ := z
  simp only [wires4,map_sum,Finset.sum_apply,coordinates4_pure,basis_apply,Prod.mk.injEq]
  rw [sum_eq_single i₀]
  swap; · intro i _ hi; simp [Ne.symm hi]
  swap; · simp
  rw [sum_eq_single j₀]
  swap; · intro j _ hj; simp [Ne.symm hj]
  swap; · simp
  rw [sum_eq_single l₀]
  swap; · intro l _ hl; simp [Ne.symm hl]
  swap; · simp
  rw [sum_eq_single d₀]
  swap; · intro d _ hd; simp [Ne.symm hd]
  swap; · simp
  rw [sum_eq_single m₀]
  swap; · intro m _ hm; simp [Ne.symm hm]
  swap; · simp
  rw [sum_eq_single k₀]
  swap; · intro k _ hk; simp [Ne.symm hk]
  swap; · simp
  simp only [and_self]
  split_ifs <;> first | rfl | grind

theorem wires4_ranks (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hp : 0 < p)
    (hq : 0 < q) :
    let T := coordinates4 _ _ _ _ (wires4 a b c p q r)
    (firstCut T).rank = a*(p*r) ∧ (middleCut T).rank = (b*p)*(q*r) ∧
      (lastCut T).rank = c*(q*r) := by
  let i : Fin a := ⟨0,ha⟩
  let j : Fin b := ⟨0,hb⟩
  let k : Fin c := ⟨0,hc⟩
  let d : Fin p := ⟨0,hp⟩
  let l : Fin q := ⟨0,hq⟩
  intro T
  refine ⟨?_,?_,?_⟩
  · have e : Fintype.card (Triple a p r) = a * (p*r) := by simp [Triple]
    rw [← e]
    apply matching_rank _ id
      (fun ⟨x,y,z⟩ => (x.1,y.1,z.1)) (fun _ => True)
      (fun ⟨x,y,z⟩ => x.2.1 = y.2.1 ∧ x.2.2 = z.2.1 ∧ y.2.2 = z.2.2)
    · rintro ⟨i',d',m'⟩ ⟨x,y,z⟩
      simp only [firstCut,T,Matrix.of_apply,wires4_coord,id,Prod.mk.injEq]
      congr 1; exact propext (by tauto)
    · exact fun w => ⟨w,trivial,rfl⟩
    · rintro ⟨i',d',m'⟩
      exact ⟨((i',j,l),(d',j,k),(m',l,k)),⟨rfl,rfl,rfl⟩,rfl⟩
  · have e : Fintype.card ((Fin b × Fin p) × (Fin q × Fin r)) = (b*p)*(q*r) := by simp
    rw [← e]
    apply matching_rank _ (fun ⟨w,x⟩ => ((x.2.1,w.2.1),(x.2.2,w.2.2)))
      (fun ⟨y,z⟩ => ((y.2.1,y.1),(z.2.1,z.1))) (fun ⟨w,x⟩ => w.1 = x.1)
      (fun ⟨y,z⟩ => y.2.2 = z.2.2)
    · rintro ⟨w,x⟩ ⟨y,z⟩
      simp only [middleCut,T,Matrix.of_apply,wires4_coord,Prod.mk.injEq]
      congr 1; exact propext (by tauto)
    · rintro ⟨⟨j',d'⟩,l',m'⟩
      exact ⟨((i,d',m'),(i,j',l')),rfl,rfl⟩
    · rintro ⟨⟨j',d'⟩,l',m'⟩
      exact ⟨((d',j',k),(m',l',k)),rfl,rfl⟩
  · have e : Fintype.card (Triple r q c) = c*(q*r) := by simp [Triple]; ring
    rw [← e]
    apply matching_rank _ (fun ⟨w,x,y⟩ => (w.2.2,x.2.2,y.2.2)) id
      (fun ⟨w,x,y⟩ => w.1 = x.1 ∧ w.2.1 = y.1 ∧ x.2.1 = y.2.1) (fun _ => True)
    · rintro ⟨w,x,y⟩ ⟨m',l',k'⟩
      simp only [lastCut,T,Matrix.of_apply,wires4_coord,id,Prod.mk.injEq]
      congr 1; exact propext (by tauto)
    · rintro ⟨m',l',k'⟩
      exact ⟨((i,d,m'),(i,j,l'),(d,j,k')),⟨rfl,rfl,rfl⟩,rfl⟩
    · exact fun z => ⟨z,trivial,rfl⟩

theorem mod_minor_rank {R : ℕ} {X Y : Type} [Fintype Y]
    (M : Matrix X Y ℂ) (f : Fin R → X) (g : Fin R → Y)
    (h : ∀ i j, ∃ m : ℤ, (m : ℂ) = M (f i) (g j) ∧ m ≡ (if i = j then 1 else 0) [ZMOD 2]) :
    R ≤ M.rank := by
  choose u hu hid using h
  let U : Matrix (Fin R) (Fin R) ℤ := .of u
  have det := parity_det U (fun i j => by
    have e := (ZMod.intCast_eq_intCast_iff _ _ 2).mpr (hid i j)
    simpa only [U,Matrix.of_apply,Int.cast_ite,Int.cast_one,Int.cast_zero] using e)
  have e : (Int.castRingHom ℂ).mapMatrix U = M.submatrix f g := by
    ext i j; exact hu i j
  rw [e] at det
  have hR := (M.submatrix f g).rank_of_isUnit
    ((M.submatrix f g).isUnit_iff_isUnit_det.mpr det)
  rw [Fintype.card_fin] at hR
  exact hR.symm.le.trans (M.rank_submatrix_le f g)

theorem output_prefix_rank {N R : ℕ} (Z : Hyper N → ℂ) (f : Fin R ↪ Fin N)
    (hf : ∀ i : Hyper N, i.1 ∈ Set.range f → ∃ m : ℤ,
      (m : ℂ) = Z i ∧ m ≡ diagonal4 N i [ZMOD 2]) :
    R ≤ (firstCut Z).rank ∧ R ≤ (middleCut Z).rank ∧ R ≤ (lastCut Z).rank := by
  refine ⟨mod_minor_rank _ f (fun j => (f j,f j,f j)) ?_,
    mod_minor_rank _ (fun i => (f i,f i)) (fun j => (f j,f j)) ?_,
    mod_minor_rank _ (fun i => (f i,f i,f i)) f ?_⟩
  · intro i j
    obtain ⟨m,eq,d⟩ := hf (f i,f j,f j,f j) ⟨i,rfl⟩
    exact ⟨m,eq,by simpa [diagonal4,f.injective.eq_iff] using d⟩
  · intro i j
    obtain ⟨m,eq,d⟩ := hf (f i,f i,f j,f j) ⟨i,rfl⟩
    exact ⟨m,eq,by simpa [diagonal4,f.injective.eq_iff] using d⟩
  · intro i j
    obtain ⟨m,eq,d⟩ := hf (f i,f i,f i,f j) ⟨i,rfl⟩
    exact ⟨m,eq,by simpa [diagonal4,f.injective.eq_iff] using d⟩

theorem interchange_pairs {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    (f : I → J → K → L → ℂ) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  simpa only [Fintype.sum_prod_type] using
    (sum_comm (s := univ) (t := univ) (f := fun (x : I × J) (y : K × L) =>
      f x.1 x.2 y.1 y.2))

theorem rank_factor {X Y I : Type} [Fintype I] [Fintype Y] (M : Matrix X Y ℂ)
    (f : X → I → ℂ) (g : I → Y → ℂ) (h : ∀ x y, M x y = ∑ i, f x i * g i y) :
    M.rank ≤ Fintype.card I := by
  have eq : M = Matrix.of f * Matrix.of g := by ext x y; exact h x y
  rw [eq]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.of f).rank_le_card_width

theorem Quad.upper_ranks {N : ℕ} (t : Quad (Fin N) a b c p q r) :
    (firstCut t.array).rank ≤ a*(p*r) ∧ (middleCut t.array).rank ≤ (b*p)*(q*r) ∧
      (lastCut t.array).rank ≤ c*(q*r) := by
  refine ⟨?_,?_,?_⟩
  · have e : Fintype.card (Triple a p r) = a * (p*r) := by simp [Triple]
    rw [← e]
    refine rank_factor _ (fun w u => t.one w u.1 u.2.1 u.2.2)
      (fun u v => ∑ j, ∑ l, ∑ k, t.two v.1 u.1 j l * t.three v.2.1 u.2.1 j k *
        t.four v.2.2 u.2.2 l k) ?_
    rintro w ⟨x,y,z⟩
    simp only [firstCut,Matrix.of_apply,array,value,Fintype.sum_prod_type,mul_sum]
    apply sum_congr rfl; intro i _
    rw [interchange_pairs]
    repeat' (apply sum_congr rfl; intro _ _)
    ring
  · have e : Fintype.card ((Fin b × Fin p) × (Fin q × Fin r)) = (b*p)*(q*r) := by simp
    rw [← e]
    refine rank_factor _
      (fun w u => ∑ i, t.one w.1 i u.1.2 u.2.2 * t.two w.2 i u.1.1 u.2.1)
      (fun u v => ∑ k, t.three v.1 u.1.2 u.1.1 k * t.four v.2 u.2.2 u.2.1 k) ?_
    rintro ⟨w,x⟩ ⟨y,z⟩
    simp only [middleCut,Matrix.of_apply,array,value,Fintype.sum_prod_type]
    rw [permute_six]
    apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro d _
    conv_rhs =>
      arg 2; ext l; arg 2; ext m; rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro l _
    rw [sum_comm]
    simp only [sum_mul]
    repeat' (apply sum_congr rfl; intro _ _)
    ring
  · have e : Fintype.card (Triple c q r) = c*(q*r) := by simp [Triple]
    rw [← e]
    refine rank_factor _ (fun v u => ∑ j, ∑ d, ∑ i,
      t.one v.1 i d u.2.2 * t.two v.2.1 i j u.2.1 * t.three v.2.2 d j u.1)
      (fun u z => t.four z u.2.2 u.2.1 u.1) ?_
    rintro ⟨w,x,y⟩ z
    simp only [lastCut,Matrix.of_apply,array,value,Fintype.sum_prod_type,sum_mul]
    rw [permute_six]
    rw [← Fintype.sum_prod_type (f := fun (u : Fin b × Fin p) =>
      ∑ k, ∑ l, ∑ m, ∑ i, t.one w i u.2 m * t.two x i u.1 l *
        t.three y u.2 u.1 k * t.four z m l k)]
    rw [sum_comm]
    apply sum_congr rfl; intro k _
    rw [sum_comm]
    apply sum_congr rfl; intro l _
    rw [sum_comm]
    simp only [Fintype.sum_prod_type]

def restrict4 {R N : ℕ} (f : Fin R ↪ Fin N) (Z : Hyper N → ℂ) (w : Hyper R) : ℂ :=
  Z (f w.1, f w.2.1, f w.2.2.1, f w.2.2.2)

theorem Maps4.prefix_ranks {N Q : ℕ} {ε : ℝ} {noG : Bool}
    (t : Maps4 N a b c p q r) (hQ : 1 ≤ Q) (he : 0 ≤ ε)
    (h : Admissible (coeff4 N) (shared4 N) t.output 0 Q ε noG) :
    let R := retain N 0 ε
    let Z := coeff4 N t.output
    ∃ f : Fin R ↪ Fin N, (∀ w : Hyper R, ∃ m : ℤ, (m : ℂ) = restrict4 f Z w ∧
      m ≡ diagonal4 R w [ZMOD 2]) ∧
      (R ≤ (firstCut (restrict4 f Z)).rank ∧ (firstCut (restrict4 f Z)).rank ≤
        (firstCut Z).rank ∧ (firstCut Z).rank ≤ a*(p*r)) ∧
      (R ≤ (middleCut (restrict4 f Z)).rank ∧ (middleCut (restrict4 f Z)).rank ≤
        (middleCut Z).rank ∧ (middleCut Z).rank ≤ (b*p)*(q*r)) ∧
      (R ≤ (lastCut (restrict4 f Z)).rank ∧ (lastCut (restrict4 f Z)).rank ≤
        (lastCut Z).rank ∧ (lastCut Z).rank ≤ c*(q*r)) := by
  rw [admissible_four he] at h
  obtain ⟨f,hf⟩ := h.restrict hQ Prod.fst
  intro R Z
  have ht (w : Hyper R) : ∃ m : ℤ, (m : ℂ) = restrict4 f Z w ∧ m ≡ diagonal4 R w [ZMOD 2] := by
    obtain ⟨i,j,k,l⟩ := w
    obtain ⟨m,e,d⟩ := hf (f i,f j,f k,f l) ⟨i,rfl⟩
    exact ⟨m,e,by simpa [diagonal4,f.injective.eq_iff] using d⟩
  obtain ⟨h₁,h₂,h₃⟩ := output_prefix_rank (restrict4 f Z)
    (Function.Embedding.refl (Fin R)) (fun w _ => ht w)
  have upper := t.rows.upper_ranks
  rw [← t.coeff] at upper
  exact ⟨f,ht,⟨h₁,(firstCut Z).rank_submatrix_le f
      (fun w : Fin R × Fin R × Fin R => (f w.1,f w.2.1,f w.2.2)),upper.1⟩,
    ⟨h₂,(middleCut Z).rank_submatrix_le
      (fun w : Fin R × Fin R => (f w.1,f w.2))
      (fun w : Fin R × Fin R => (f w.1,f w.2)),upper.2.1⟩,
    ⟨h₃,(lastCut Z).rank_submatrix_le
      (fun w : Fin R × Fin R × Fin R => (f w.1,f w.2.1,f w.2.2)) f,upper.2.2⟩⟩
