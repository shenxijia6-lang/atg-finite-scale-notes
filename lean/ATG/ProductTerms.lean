import ATG.TriangleWires

/-! Inside the product model, keep the original alphabet and the
number of copies. Only the local output bases are permuted. -/
namespace ATG
open Finset PiTensorProduct Real
open scoped Classical
noncomputable section

variable {d : ℕ} (hd : 1 ≤ d) (n : ℕ)

abbrev termAtPower (t : Term (d^n)) : WireTerm ((commonLabel (Fin 3) hd).localPower n) where
  input := t.asWire.input
  wires := t.asWire.wires
  maps s := ((renameBasis (wordAt hd n s)).symm.toLinearMap).comp (t.asWire.maps s)

theorem termAtPower_output (t : Term (d^n)) :
    wordMap (Fin 3) hd n (termAtPower hd n t).output = t.asWire.output := by
  let f := fun s : Fin 3 => renameBasis (wordAt hd n s)
  have e (s : Fin 3) : (f s).toLinearMap.comp ((termAtPower hd n t).maps s) = t.asWire.maps s := by
    change (f s).toLinearMap.comp ((f s).symm.toLinearMap.comp _) = _
    ext; simp
  change PiTensorProduct.map (fun s => (f s).toLinearMap)
    (PiTensorProduct.map (termAtPower hd n t).maps t.asWire.input.tensor) = _
  rw [← LinearMap.comp_apply,← PiTensorProduct.map_comp]
  simp_rw [e]
  rfl

variable {a h C ε : ℝ} {m k b q : ℕ} {noG : Bool} (t : Fin k → Term (d^n))

def wordOutput := ∑ i, (termAtPower hd n (t i)).output

theorem wordOutput_sum :
    asTriple (d^n) (wordMap (Fin 3) hd n (wordOutput hd n t)) = ∑ i, (t i).maps.output := by
  simp only [wordOutput,map_sum,termAtPower_output,Term.asWire_output]

theorem wordOutput_admissible :
    Admissible (siteCoeff _).toLinearMap ((triangleLabel hd).power n)
        (wordOutput hd n t) b q ε noG ↔
      Admissible (coeff3 (d^n)) (shared3 (d^n)) (∑ i, (t i).maps.output) b q ε noG := by
  rw [← word_admissible3,wordOutput_sum]

theorem wordMap_norm {S : Type} [Fintype S] [Nonempty S]
    (X : SiteTensor ((commonLabel S hd).localPower n)) :
    siteNorm X = siteNorm (wordMap S hd n X) := by
  simp only [siteNorm,word_coord]
  exact congrArg Real.sqrt (Equiv.sum_comp (wordCells S hd n).symm (fun w => ‖siteCoeff _ X w‖^2)).symm

theorem asTriple_norm {N : ℕ} (X : SiteTensor (fun _ : Fin 3 => Fin N)) :
    siteNorm X = frob (coeff3 N) (asTriple N X) :=
  (format_norm (I := fun _ : Fin 3 => Fin N) (cubeCells N) (tripleCoeff N) X).symm

theorem siteNorm_instances {S : Type} [Fintype S] {I : S → Type}
    (a b : ∀ s, Fintype (I s)) (X : SiteTensor I) :
    @siteNorm S _ I a X = @siteNorm S _ I b X := by
  rw [Subsingleton.elim a b]

theorem wordOutput_budget
    (he : frob (coeff3 (d^n)) (shared3 (d^n) - ∑ i, (t i).maps.output) ≤ ε * √(d^n:ℕ)) :
    siteNorm ((commonLabel (Fin 3) hd).power n - wordOutput hd n t) /
      siteNorm ((commonLabel (Fin 3) hd).power n) ≤ ε := by
  have norm (X : SiteTensor ((commonLabel (Fin 3) hd).localPower n)) :
      siteNorm X = frob (coeff3 (d^n)) (asTriple (d^n) (wordMap (Fin 3) hd n X)) := by
    refine Eq.trans ?_ ((wordMap_norm hd n X).trans (asTriple_norm _))
    exact siteNorm_instances _ _ _
  have p : 0 < siteNorm ((commonLabel (Fin 3) hd).power n) :=
    lt_of_lt_of_eq ((commonLabel (Fin 3) hd).power_norm_pos n) (siteNorm_instances _ _ _)
  rw [div_le_iff₀ p]
  rw [norm,norm,map_sub,map_sub,
    show asTriple (d^n) (wordMap (Fin 3) hd n ((commonLabel (Fin 3) hd).power n)) = _ from word_target3 hd n,wordOutput_sum]
  have v : frob (coeff3 (d^n)) (shared3 (d^n)) = √(d^n:ℕ) := tensor_norm3 _
  rwa [v]

theorem wordOutput_price (ha : 0 < a) (hb : a < 1)
    (F : SiteSpectrum (trianglePlacement ha hb h)) (hk : k ≤ m)
    (top : IsGreatest (Set.range (fun i => (t i).cost a h)) C) :
    sitePrice F (wordOutput hd n t) ≤ C + Delta a h * B m := by
  obtain ⟨i,_⟩ := top.1
  have kp : 1 ≤ k := Nat.zero_lt_of_lt i.isLt
  rw [← triangle_semi_placed ha hb]
  exact product_sum_price F (fun j => termAtPower hd n (t j)) kp hk
    (fun j => ((t j).asWire_cost ha hb h).le.trans (top.2 ⟨j,rfl⟩))

theorem triangle_center_power (ha : 0 < a) (hb : a < 1) (h : ℝ) :
    (triangleLabel hd).starCost (trianglePlacement ha hb h) n (a,h) = delta a h * B (d^n) := by
  have scale : (triangleLabel hd).starCost (trianglePlacement ha hb h) n (a,h) =
      n * (triangleLabel hd).starCost (trianglePlacement ha hb h) 1 (a,h) := by
    simp [LabelFamily.starCost,LabelFamily.power_weight,mul_sub]
  rw [scale,triangle_center_cost,center_at_C,B_pow]
  ring

theorem triangle_target_power (ha : 0 < a) (hb : a < 1) (h : ℝ) :
    (triangleLabel hd).powerWeight (trianglePlacement ha hb h) n = Delta a h * B (d^n) := by
  rw [triangle_power_weight,B_pow]; ring

