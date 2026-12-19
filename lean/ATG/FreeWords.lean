import ATG.WirePowers
import ATG.PlaneResults

/-! The grid-free relaxation in T05 and T12 before grouping parallel
wires. Use only a relative Frobenius bound, with no arithmetic test. -/
namespace ATG
open Real
noncomputable section

variable {d m : ℕ} {a h ε : ℝ} (hd : 1 ≤ d) (n : ℕ)

def freeMaximum (P : Fin 3 ↪ Plane) (m : ℕ) (ε : ℝ) : Set ℝ :=
  {C | ∃ k, k ≤ m ∧ ∃ t : Fin k → WireTerm ((commonLabel (Fin 3) hd).localPower n),
    siteNorm ((commonLabel (Fin 3) hd).power n - ∑ i, (t i).output) ≤
      ε * siteNorm ((commonLabel (Fin 3) hd).power n) ∧
    IsGreatest (Set.range (fun i => (t i).cost P)) C}

theorem free_error (Z : SiteTensor ((commonLabel (Fin 3) hd).localPower n)) :
    siteNorm ((commonLabel (Fin 3) hd).power n - Z) ≤
      ε * siteNorm ((commonLabel (Fin 3) hd).power n) ↔
    frob (coeff3 (d^n))
      (shared3 (d^n) - asTriple (d^n) (wordMap (Fin 3) hd n Z)) ≤ ε * √(d^n:ℕ) := by
  have norm (X : SiteTensor ((commonLabel (Fin 3) hd).localPower n)) :
      siteNorm X = frob (coeff3 (d^n)) (asTriple (d^n) (wordMap (Fin 3) hd n X)) := by
    refine Eq.trans ?_ ((wordMap_norm hd n X).trans (asTriple_norm _))
    exact siteNorm_instances _ _ _
  rw [norm,norm,map_sub,map_sub,
    show asTriple (d^n) (wordMap (Fin 3) hd n ((commonLabel (Fin 3) hd).power n)) = _
      from word_target3 hd n,
    show frob (coeff3 (d^n)) (shared3 (d^n)) = √(d^n:ℕ) from tensor_norm3 _]

theorem free_three (ha : 0 < a) (hb : a < 1) :
    freeMaximum hd n (trianglePlacement ha hb h) m ε = complexPrices a h (d^n) m ε := by
  ext C
  constructor
  · rintro ⟨k,hk,t,small,top⟩
    refine ⟨k,hk,fun i => toTerm (fromWords hd n (t i)),?_,?_⟩
    · rw [free_error] at small
      simp only [map_sum,fromWords_output] at small
      simp only [toTerm_output]
      exact small
    · simp_rw [fun i => toTerm_cost (fromWords hd n (t i)) ha hb h]
      exact top
  · rintro ⟨k,hk,t,small,top⟩
    refine ⟨k,hk,fun i => onWords hd n (t i).asWire,?_,?_⟩
    · rw [free_error]
      simp only [map_sum,onWords_output,Term.asWire_output]
      exact small
    · change IsGreatest (Set.range (fun i => (t i).asWire.cost (trianglePlacement ha hb h))) C
      simp_rw [Term.asWire_cost]
      exact top

theorem free_attained (ha : 0 < a) (hb : a < 1) (hm : 1 ≤ m)
    (he : 0 ≤ ε) (hs : ε < 1) (h : ℝ) :
    let P := trianglePlacement ha hb h
    let costs := freeMaximum hd n P m ε
    IsLeast costs (sInf costs) ∧
      ∀ b q, powerMaximum hd n P true m b q ε ⊆ costs ∧
        sInf costs ≤ sInf (powerMaximum hd n P true m b q ε) := by
  simp only [free_three,power_three]
  have t := grid_free_min ha hb (Nat.one_le_pow n d hd) hm he hs h
  exact ⟨t.1,fun b q => ⟨grid_free_superset ..,t.2 b q⟩⟩

theorem free_lower81 (ha : 0 < a) (hb : a < 1) (hm : 1 ≤ m)
    (he : 0 ≤ ε) (hs : ε < 1) (ht : 0 < theta (alpha ε) 0)
    (laws : PlanarLaws) (flat : Theorem58) (comp : Theorem81Complex) :
    let D := Delta a h
    D * (B (d^n)-B m) -
        (alpha ε*(delta a h*B (d^n)) + D*entropy (alpha ε) 0)/(1-alpha ε) ≤
      sInf (freeMaximum hd n (trianglePlacement ha hb h) m ε) := by
  rw [free_three]
  simpa only [loss,theta,add_zero,sub_zero,complexMin] using
    (plane_complex_lower (h := h) laws flat comp ha hb (Nat.one_le_pow n d hd) hm he hs ht).1

theorem free_lower83 (ha : 0 < a) (hb : a < 1) (hm : 1 ≤ m)
    (he : 0 ≤ ε) (hs : ε < 1)
    (laws : PlanarLaws) (flat : Theorem58) (comp : Theorem83) :
    Delta a h * bits ((1-ε^2)*(d^n:ℕ)/m) ≤
      sInf (freeMaximum hd n (trianglePlacement ha hb h) m ε) := by
  rw [free_three]
  exact (plane_cosine_lower laws flat comp ha hb (Nat.one_le_pow n d hd) hm he hs).1

