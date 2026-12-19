import ATG.OutputIdeal

/-! Elimination and the comparison with D_out, degree by degree. -/
namespace ATG
open Submodule Module
noncomputable section

theorem rank_mod_relations {A B C : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]
    (f : A →ₗ[ℂ] B) (q : A →ₗ[ℂ] C)
    (L : Submodule ℂ A) (R : Submodule ℂ B) [Module.Finite ℂ L] [Module.Finite ℂ R]
    (kill : ∀ x ∈ L, q x = 0 → f x ∈ R) :
    finrank ℂ ↥(L.map f ⊔ R) ≤ finrank ℂ (L.map q) + finrank ℂ R := by
  let U := L ⊓ LinearMap.ker q
  obtain ⟨W,hw⟩ := U.exists_isCompl
  let D := W ⊓ L
  have d : D ≤ L := inf_le_right
  haveI := finiteDimensional_of_le d
  have s : U ⊔ D = L := by
    unfold D
    rw [← sup_inf_assoc_of_le W (show U ≤ L from inf_le_left),hw.sup_eq_top,top_inf_eq]
  have i : U ⊓ D = ⊥ := by
    unfold D
    rw [← inf_assoc,hw.inf_eq_bot,bot_inf_eq]
  have inj : Function.Injective (q.domRestrict D) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x,hx⟩ e
    have m : x ∈ U ⊓ D := ⟨⟨d hx,LinearMap.mem_ker.mpr e⟩,hx⟩
    rw [i,Submodule.mem_bot] at m
    exact Subtype.ext m
  have dim := LinearMap.finrank_range_of_inj inj
  rw [LinearMap.range_domRestrict] at dim
  have incl : U.map f ≤ R := by
    rintro _ ⟨x,⟨hx,e⟩,rfl⟩
    exact kill x hx (LinearMap.mem_ker.mp e)
  have eq : L.map f ⊔ R = D.map f ⊔ R := by
    rw [← s,Submodule.map_sup,sup_comm _ (D.map f),sup_assoc,sup_eq_right.mpr incl]
  rw [eq]
  apply (finrank_add_le_finrank_add_finrank (D.map f) R).trans
  apply Nat.add_le_add_right
  have h := finrank_map_le f D
  rw [← dim] at h
  exact h.trans (finrank_mono (Submodule.map_mono d))

variable {I P K : Type} [Fintype I] [Fintype P] [CommRing K] [Algebra ℂ K]
    {u v : I → K} {r : P → K} {T : I → I → I → ℤ}

theorem uv_image (u v : I → K) (n : ℕ) :
    pureSpace u v n ≤ (uvLinear I ^ n : Submodule ℂ _).map (substUV u v).toLinearMap := by
  apply span_le.mpr
  rintro _ ⟨p,rfl⟩
  refine Submodule.mem_map.mpr ⟨_,uv_power (uVar I) (vVar I) (0 : Empty → UVPoly I) p,?_⟩
  simp only [AlgHom.toLinearMap_apply,uv,mon,map_mul,map_prod,map_pow,subst_u,subst_v]

omit [Fintype P] in
theorem eliminate_linear (u v : I → K) (r : P → K) (n : ℕ) :
    linSpace u v r ^ n ≤ (uvLinear I ^ n : Submodule ℂ _).map (substUV u v).toLinearMap ⊔
      relations (linSpace u v r) (relSpace r) n := by
  have h : linSpace u v r ^ n ≤ pureSpace u v n ⊔ relations (linSpace u v r) (relSpace r) n := by
    cases n with
    | zero =>
      rw [pow_zero]
      exact (one_le.mpr (pure_one u v)).trans le_sup_left
    | succ k => exact split_degree u v r k
  exact h.trans (sup_le_sup_right (uv_image u v n) _)

def outLinear (T : I → I → I → ℤ) :=
  linSpace (outMap T ∘ uVar I) (outMap T ∘ vVar I) (0 : Empty → OutputRing T)

theorem output_comparison (eqn : ∀ i, equation T u v i ∈ relSpace r * linSpace u v r) (n : ℕ) :
    hilbert (linSpace u v r) (relSpace r) n ≤ hilbert (outLinear T) ⊥ n := by
  have w : relSpace r ≤ linSpace u v r := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact lin_r u v r i
  haveI := finite_lin u v r n
  haveI := finiteDimensional_of_le (relations_le w n)
  haveI : Module.Finite ℂ ↥(uvLinear I ^ n) :=
    finite_lin (uVar I) (vVar I) (0 : Empty → UVPoly I) n
  have t := (finrank_mono (eliminate_linear u v r n)).trans
    (rank_mod_relations (substUV u v).toLinearMap (outMap T).toLinearMap _ _
      (fun _ h e => eval_out_kernel eqn h e))
  rw [Submodule.map_pow,map_uvLinear] at t
  have b : relations (outLinear T) ⊥ n = ⊥ := by cases n <;> simp [relations]
  unfold hilbert
  rw [b,finrank_bot,Nat.cast_zero,sub_zero,sub_le_iff_le_add]
  exact_mod_cast t

theorem output_bound [DecidableEq I] (ht : ModDiag T) {k n : ℕ} (hk : k ≤ n) :
    hilbert (outLinear T) ⊥ k ≤ countLe (goodWt (I := I) (n := n)) k := by
  have z : relSpace (0 : Empty → OutputRing T) = ⊥ := by simp [relSpace]
  rw [← z]
  apply normal_bound ht _ hk
  intro i
  rw [output_vanish]
  exact Submodule.zero_mem _
