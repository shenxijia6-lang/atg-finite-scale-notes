import ATG.ExactModels

namespace ATG
open Finset Real
noncomputable section

variable {N R m K x y z : ℕ} {ε : ℝ}

theorem tail_exact {I : Type} [Fintype I] [DecidableEq I] (first : I → Fin N) (diag : Fin N → I)
    (hdiag : Function.LeftInverse first diag)
    {Y Z : I → ℂ} (hy : ∀ i, Y i = if diag (first i) = i then 1 else 0)
    (hZ : ∀ i, Z i = if (first i).val < R then Y i else 0) (hR : R ≤ N) :
    (errorSupport (Y-Z)).card = N-R ∧ ∑ i, ‖(Y-Z) i‖^2 = ((N-R:ℕ) : ℝ) := by
  classical
  let s := (univ.filter fun a : Fin N => a.val < R)ᶜ
  have sc : s.card = N-R := by
    unfold s; rw [card_compl,first_labels hR,Fintype.card_fin]
  have e (i : I) : (Y-Z) i = if i ∈ s.image diag then 1 else 0 := by
    have m : i ∈ s.image diag ↔ ¬ (first i).val < R ∧ diag (first i) = i := by
      constructor
      · intro h
        obtain ⟨a,ha,rfl⟩ := mem_image.mp h
        simpa [s,hdiag a] using ha
      · rintro ⟨h,p⟩
        exact mem_image.mpr ⟨first i,by simpa [s] using h,p⟩
    rw [Pi.sub_apply,hZ,hy]
    simp only [m,ite_and]
    split_ifs <;> simp_all only [sub_zero,sub_self]
  have c := (card_image_of_injective s hdiag.injective).trans sc
  constructor
  · have a : errorSupport (Y-Z) = s.image diag := by ext i; simp [errorSupport,e]
    rw [a,c]
  · calc
      _ = ∑ i, if i ∈ s.image diag then (1:ℝ) else 0 := by
        apply sum_congr rfl; intro i _
        rw [e]; split <;> simp
      _ = _ := by rw [sum_boole]; rw [show univ.filter (fun i => i ∈ s.image diag) = s.image diag by ext; simp,c]

theorem tri_tail (hR : R ≤ N) {Z : Out3 N}
    (hZ : ∀ i j k : Fin N, coeff3 N Z (i,j,k) =
      if i.val < R ∧ i = k ∧ j = k then 1 else 0) :
    (errorSupport (coeff3 N (shared3 N-Z))).card = N-R ∧
      frob (coeff3 N) (shared3 N-Z) = √((N-R:ℕ) : ℝ) := by
  have u := tail_exact (I := Cube N) Prod.fst (fun i => (i,i,i)) (fun _ => rfl)
    (Y := coeff3 N (shared3 N)) (Z := coeff3 N Z) (by
      rintro ⟨i,j,k⟩
      simp [shared3_coeff,diagonal3,diag3]
      split_ifs <;> grind) (by
      rintro ⟨i,j,k⟩
      simp [hZ,shared3_coeff,diagonal3,diag3,ite_and]) hR
  unfold frob
  rw [map_sub]
  exact ⟨u.1,congrArg Real.sqrt u.2⟩

theorem block_tail (hR : R ≤ N) {t : Tri (Fin K) x y z} (et : ExactBlock t)
    {f : Fin N → Fin m × Fin K}
    (inj : ∀ i j : Fin N, i.val < R → j.val < R → (f i = f j ↔ i = j)) :
    let Z := ∑ s : Fin m, (t.gate f R s).maps.output
    (errorSupport (coeff3 N (shared3 N-Z))).card = N-R ∧
      frob (coeff3 N) (shared3 N-Z) = √((N-R:ℕ) : ℝ) := by
  apply tri_tail hR
  intro i j k
  simp only [map_sum,Finset.sum_apply,Maps3.coeff,Tri.maps_rows,Tri.array,
    gate_value et inj,sum_ite_eq,mem_univ,if_true]

theorem route_tail (hR : R ≤ N) :
    let Z := (routeTree R N).maps.output
    (errorSupport (coeff4 N (shared4 N + (-1:ℂ) • Z))).card = N-R ∧
      frob (coeff4 N) (shared4 N + (-1:ℂ) • Z) = √((N-R:ℕ) : ℝ) := by
  intro Z
  have u := tail_exact (I := Hyper N) Prod.fst (fun i => (i,i,i,i)) (fun _ => rfl)
    (Y := coeff4 N (shared4 N)) (Z := coeff4 N Z) (by
      rintro ⟨i,j,k,l⟩
      simp [shared4_coeff,diagonal4]
      split_ifs <;> grind) (by
      rintro ⟨i,j,k,l⟩
      simp [Z,Maps4.coeff,Quad.maps_rows,route_eval,shared4_coeff,diagonal4,ite_and]) hR
  unfold frob
  rw [map_add,map_smul,neg_one_smul,← sub_eq_add_neg]
  exact ⟨u.1,congrArg Real.sqrt u.2⟩

theorem tail_budget (hn : 0 < N) (he : 0 ≤ ε) (hs : ε < 1) :
    √((N-retain N 0 ε:ℕ) : ℝ) ≤ ε * √N := by
  rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt (by positivity)]
  exact ⟨by positivity,(omitted he hs hn).2.2⟩

theorem block_profile (hn : 0 < N) (hm : 0 < m) (he : 0 ≤ ε) (hs : ε < 1)
    {t : Tri (Fin (block (retain N 0 ε) m)) x y z} (et : ExactBlock t) :
    let R := retain N 0 ε
    let K := block R m
    ∃ f : Fin N → Fin m × Fin K,
      (∀ i j : Fin N, i.val < R → j.val < R → (f i = f j ↔ i = j)) ∧
      let Z := ∑ s : Fin m, (t.gate f R s).maps.output
      (errorSupport (coeff3 N (shared3 N-Z))).card = N-R ∧
      frob (coeff3 N) (shared3 N-Z) = √((N-R:ℕ) : ℝ) ∧ √((N-R:ℕ) : ℝ) ≤ ε * √N := by
  obtain ⟨f,inj⟩ := label_code N (omitted he hs hn).1 hm
  have e := block_tail (omitted he hs hn).2.1 et inj
  exact ⟨f,inj,e.1,e.2,tail_budget hn he hs⟩

theorem route_profile (hn : 0 < N) (he : 0 ≤ ε) (hs : ε < 1) :
    let R := retain N 0 ε
    let Z := (routeTree R N).maps.output
    let L := shared4 N + (-1:ℂ) • Z
    shared4 N = Z + 0 + L ∧
    (errorSupport (coeff4 N L)).card = N-R ∧
    frob (coeff4 N) L = √((N-R:ℕ) : ℝ) ∧ √((N-R:ℕ) : ℝ) ≤ ε * √N := by
  have e := route_tail (omitted he hs hn).2.1
  refine ⟨?_,e.1,e.2,tail_budget hn he hs⟩
  apply coeff4_inj
  rw [add_zero,map_add,map_add,map_smul,neg_one_smul]
  abel
