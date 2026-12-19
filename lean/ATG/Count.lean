import ATG.Eliminate
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Tactic.Linarith

namespace ATG
open Finset Submodule Module
noncomputable section

variable {I P K D : Type} [Fintype I] [Fintype P] [Fintype D] [CommRing K] [Algebra ℂ K]

theorem independent_powers {x : D → K} (hx : AlgebraicIndependent ℂ x) (n : ℕ) :
    LinearIndependent ℂ (fun a : D → Fin (n+1) => mon x (fun i => (a i).val)) := by
  classical
  let e : (D → Fin (n+1)) → (D →₀ ℕ) :=
    fun a => Finsupp.equivFunOnFinite.symm (fun i => (a i).val)
  have inj : Function.Injective e := by
    intro a b h
    have eq := Finsupp.equivFunOnFinite.symm.injective h
    exact funext fun i => Fin.ext (congrFun eq i)
  have li := (MvPolynomial.basisMonomials D ℂ).linearIndependent.map'
    (MvPolynomial.aeval x).toLinearMap
    (LinearMap.ker_eq_bot.mpr (algebraicIndependent_iff_injective_aeval.mp hx))
  convert li.comp e inj using 1 <;> try rfl
  funext a
  simp only [Function.comp_apply, AlgHom.toLinearMap_apply, MvPolynomial.coe_basisMonomials,
    MvPolynomial.aeval_monomial, map_one, one_mul]
  rw [Finsupp.prod_fintype _ _ (by simp)]
  rfl
