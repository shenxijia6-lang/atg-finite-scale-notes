import FiniteSupplement.Path

/-! Supplement, lemma 2. Use the first N labels of AC to record the pair
(s,β). A checks s and C checks β. All remaining AC labels are killed. -/
namespace ATG.FiniteSupplement
open Finset
noncomputable section
variable {N x y z : ℕ}

def pairCheck (e : Fin N ≃ Fin z × Fin y) (f : Fin N ↪ Fin x) :
    Tri (Fin N) x y z where
  left i a s := if a = f i ∧ s = (e i).1 then 1 else 0
  right j s b := if s = (e j).1 ∧ b = (e j).2 then 1 else 0
  out k a b := if a = f k ∧ b = (e k).2 then 1 else 0

theorem pairCheck_exact (e : Fin N ≃ Fin z × Fin y) (f : Fin N ↪ Fin x) :
    (pairCheck e f).maps.output = shared3 N := by
  apply (pairCheck e f).exact_iff.mpr
  intro i j k
  rw [Tri.value, sum_eq_single_of_mem (f i) (mem_univ _)]
  · rw [sum_eq_single_of_mem (e j).2 (mem_univ _)]
    · rw [sum_eq_single_of_mem (e j).1 (mem_univ _)]
      · by_cases h : i = k
        · subst i
          have eq : j = k ↔ (e j).1 = (e k).1 ∧ (e j).2 = (e k).2 :=
            e.injective.eq_iff.symm.trans Prod.ext_iff
          simp [pairCheck, eq, ite_and]
          split_ifs <;> rfl
        · simp [pairCheck, f.injective.ne h, h]
      · intro s _ hs
        simp [pairCheck,hs]
    · intro b _ hb
      simp [pairCheck,hb]
  · intro a _ ha
    simp [pairCheck,ha]

theorem full_converse (_hn : 0 < N) (he : y*z = N) (hx : N ≤ x) :
    ∃ T : Maps3 N x y z, T.output = shared3 N := by
  let e := Fintype.equivOfCardEq (α := Fin N) (β := Fin z × Fin y)
    (by simp only [Fintype.card_fin,Fintype.card_prod, Nat.mul_comm z y, he])
  let f := Fin.castLEEmb hx
  exact ⟨_,pairCheck_exact e f⟩

theorem full_iff (hn : 0 < N) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (he : y*z = N) :
    (∃ T : Maps3 N x y z, T.output = shared3 N) ↔ N ≤ x := by
  constructor
  · rintro ⟨T,ht⟩
    obtain ⟨_,_,_,u⟩ := (single_of_maps T ⟨hx,hy,hz⟩ ht).to_uvw
    exact u.full he
  · exact full_converse hn he

theorem necessary_not_sufficient :
    capacity 3 2 2 = 4 ∧ ¬ ∃ T : Maps3 4 3 2 2, T.output = shared3 4 := by
  rw [full_iff (by decide) (by decide) (by decide) (by decide) (by decide)]
  exact ⟨capacity_322, by decide⟩

theorem alternative_four : ATGSupplement.Single 4 4 2 2 :=
  single_iff.mpr ⟨by decide, full_converse (by decide) (by decide) le_rfl⟩

end
end ATG.FiniteSupplement
