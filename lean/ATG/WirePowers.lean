import ATG.WireDomains

/-! Arbitrary lists with maps into the actual grouped word alphabets.
All maps, including the maps on inactive readers, are transported
in the two directions before the maximum is taken. -/
namespace ATG
open Finset PiTensorProduct
open scoped Classical
noncomputable section

variable {S : Type} [Fintype S] [Nonempty S] {d : ℕ} (hd : 1 ≤ d) (n : ℕ)

def onWords (t : WireTerm (fun _ : S => Fin (d^n))) :
    WireTerm ((commonLabel S hd).localPower n) where
  input := t.input
  wires := t.wires
  maps s := ((renameBasis (wordAt hd n s)).symm.toLinearMap).comp (t.maps s)

def fromWords (t : WireTerm ((commonLabel S hd).localPower n)) :
    WireTerm (fun _ : S => Fin (d^n)) where
  input := t.input
  wires := t.wires
  maps s := ((renameBasis (wordAt hd n s)).toLinearMap).comp (t.maps s)

theorem fromWords_output (t : WireTerm ((commonLabel S hd).localPower n)) :
    wordMap S hd n t.output = (fromWords hd n t).output := by
  change PiTensorProduct.map (fun s => (renameBasis (wordAt hd n s)).toLinearMap)
    (PiTensorProduct.map t.maps t.input.tensor) = _
  rw [← LinearMap.comp_apply,← PiTensorProduct.map_comp]
  rfl

theorem onWords_output (t : WireTerm (fun _ : S => Fin (d^n))) :
    wordMap S hd n (onWords hd n t).output = t.output := by
  rw [fromWords_output]
  have e : (fromWords hd n (onWords hd n t)).maps = t.maps := by
    funext s
    let f := renameBasis (wordAt hd n s)
    change f.toLinearMap.comp (f.symm.toLinearMap.comp (t.maps s)) = _
    ext; simp
  simp only [WireTerm.output,e]
  rfl

variable {b q m : ℕ} {ε a h : ℝ} {noG : Bool}

def powerMaximum (P : Fin 3 ↪ Plane) (noG : Bool) (m b q : ℕ) (ε : ℝ) : Set ℝ :=
  {C | ∃ k, k ≤ m ∧ ∃ t : Fin k → WireTerm ((commonLabel (Fin 3) hd).localPower n),
    Admissible (siteCoeff _).toLinearMap ((commonLabel (Fin 3) hd).power n)
      (∑ i, (t i).output) b q ε noG ∧
    IsGreatest (Set.range (fun i => (t i).cost P)) C}

def powerSingle (P : Fin 4 ↪ Plane) (noG : Bool) (q : ℕ) (ε : ℝ) : Set ℝ :=
  {C | ∃ t : WireTerm ((commonLabel (Fin 4) hd).localPower n),
    Admissible (siteCoeff _).toLinearMap ((commonLabel (Fin 4) hd).power n) t.output 0 q ε noG ∧
    t.cost P = C}

theorem words_three_iff (Z : SiteTensor ((commonLabel (Fin 3) hd).localPower n)) :
    Admissible (siteCoeff _).toLinearMap ((commonLabel (Fin 3) hd).power n) Z b q ε noG ↔
      WireAdmissible (wordMap (Fin 3) hd n Z) b q ε noG :=
  (word_admissible3 hd n Z).symm.trans (wire_error_three _).symm

theorem words_four_iff (Z : SiteTensor ((commonLabel (Fin 4) hd).localPower n)) :
    Admissible (siteCoeff _).toLinearMap ((commonLabel (Fin 4) hd).power n) Z b q ε noG ↔
      WireAdmissible (wordMap (Fin 4) hd n Z) b q ε noG :=
  (word_admissible4 hd n Z).symm.trans (wire_error_four _).symm

theorem power_three (ha : 0 < a) (hb : a < 1) :
    powerMaximum hd n (trianglePlacement ha hb h) noG m b q ε =
      actualPrices a noG (d^n) m b q ε h := by
  rw [← wire_domain_three ha hb]
  ext C
  constructor
  · rintro ⟨k,hk,t,ad,top⟩
    refine ⟨k,hk,fun i => fromWords hd n (t i),?_,top⟩
    rw [words_three_iff,map_sum] at ad
    simp_rw [fromWords_output] at ad
    exact ad
  · rintro ⟨k,hk,t,ad,top⟩
    refine ⟨k,hk,fun i => onWords hd n (t i),?_,top⟩
    rw [words_three_iff,map_sum]
    simp only [onWords_output]
    exact ad

theorem power_four (P : Fin 4 ↪ Plane) :
    powerSingle hd n P noG q ε = layoutPrices (layoutOf P) noG (d^n) q ε := by
  rw [← wire_domain_four]
  ext C
  constructor
  · rintro ⟨t,ad,top⟩
    refine ⟨fromWords hd n t,?_,top⟩
    rwa [words_four_iff,fromWords_output] at ad
  · rintro ⟨t,ad,top⟩
    refine ⟨onWords hd n t,?_,top⟩
    rwa [words_four_iff,onWords_output]

