import ATG.WordTargets

/-! Coordinate permutations preserve both grids and the Frobenius budget
in both directions. -/
namespace ATG
open Finset
open scoped Classical
noncomputable section

variable {I J V W : Type} [Fintype I] [Fintype J]
    [AddCommMonoid V] [AddCommMonoid W] [Module ℂ V] [Module ℂ W]
    {b q : ℕ} {ε : ℝ} {noG : Bool}

theorem transport_admissible {c : V →ₗ[ℂ] (I → ℂ)} {d : W →ₗ[ℂ] (J → ℂ)}
    (f : V ≃ₗ[ℂ] W) (e : J ≃ I) (coord : ∀ x j, d (f x) j = c x (e j)) (Y Z : V)
    (h : Admissible c Y Z b q ε noG) : Admissible d (f Y) (f Z) b q ε noG := by
  obtain ⟨G,L,s,g,u,n,p⟩ := h
  have eq (x : V) : frob d (f x) = frob c x := by
    simp only [frob,coord]
    rw [← Equiv.sum_comp e]
  refine ⟨f G,f L,by rw [s,map_add,map_add],?_,?_,?_,by rwa [eq,eq]⟩
  · intro j; rw [coord]; exact g _
  · intro j; rw [coord]; exact u _
  · intro t; rw [n t,map_zero]

theorem transport_iff {c : V →ₗ[ℂ] (I → ℂ)} {d : W →ₗ[ℂ] (J → ℂ)}
    (f : V ≃ₗ[ℂ] W) (e : J ≃ I) (coord : ∀ x j, d (f x) j = c x (e j)) (Y Z : V) :
    Admissible d (f Y) (f Z) b q ε noG ↔ Admissible c Y Z b q ε noG := by
  refine ⟨?_,transport_admissible f e coord Y Z⟩
  intro h
  have rev (x : W) (i : I) : c (f.symm x) i = d x (e.symm i) := by
    simpa using (coord (f.symm x) (e.symm i)).symm
  simpa using transport_admissible f.symm e.symm rev _ _ h

variable {S : Type} [Fintype S] [Nonempty S] {d : ℕ} (hd : 1 ≤ d) (n : ℕ)

def wordCells (S : Type) [Fintype S] [Nonempty S] (hd : 1 ≤ d) (n : ℕ) :
    Cells ((commonLabel S hd).localPower n) ≃ (S → Fin (d^n)) :=
  Equiv.piCongrRight (wordAt hd n)

theorem word_basis (w : Cells ((commonLabel S hd).localPower n)) :
    wordMap S hd n (siteBasis _ w) = siteBasis _ (wordCells S hd n w) := by
  simp only [siteBasis_pure,wordMap,PiTensorProduct.congr_tprod,rename_column]
  rfl

theorem word_coord (T : SiteTensor ((commonLabel S hd).localPower n)) (u : S → Fin (d^n)) :
    siteCoeff _ (wordMap S hd n T) u =
      siteCoeff _ T ((wordCells S hd n).symm u) := by
  conv_lhs => rw [← (siteBasis _).sum_equivFun T]
  simp only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,word_basis,siteCoeff,
    Module.Basis.equivFun_self,smul_eq_mul,← Equiv.eq_symm_apply,mul_ite,mul_one,mul_zero]
  simp

theorem word_admissible3 (T : SiteTensor ((triangleLabel hd).localPower n)) :
    Admissible (coeff3 (d^n)) (shared3 (d^n)) (asTriple _ (wordMap (Fin 3) hd n T))
      b q ε noG ↔
    Admissible (siteCoeff _).toLinearMap ((triangleLabel hd).power n) T b q ε noG := by
  rw [← word_target3 hd n]
  apply transport_iff ((wordMap (Fin 3) hd n).trans (asTriple _))
    ((cubeCells _).trans (wordCells (Fin 3) hd n).symm)
  intro X u
  exact (format_coord (I := fun _ : Fin 3 => Fin (d^n)) (cubeCells _) (tripleCoeff _)
    (wordMap (Fin 3) hd n X) u).trans (word_coord hd n X _)

theorem word_admissible4 (T : SiteTensor ((commonLabel (Fin 4) hd).localPower n)) :
    Admissible (coeff4 (d^n)) (shared4 (d^n)) (asQuad _ (wordMap (Fin 4) hd n T))
      b q ε noG ↔
    Admissible (siteCoeff _).toLinearMap ((commonLabel (Fin 4) hd).power n) T b q ε noG := by
  rw [← word_target4 hd n]
  apply transport_iff ((wordMap (Fin 4) hd n).trans (asQuad _))
    ((hyperCells _).trans (wordCells (Fin 4) hd n).symm)
  intro X u
  exact (format_coord (I := fun _ : Fin 4 => Fin (d^n)) (hyperCells _) (quadCoeff _)
    (wordMap (Fin 4) hd n X) u).trans (word_coord hd n X _)
