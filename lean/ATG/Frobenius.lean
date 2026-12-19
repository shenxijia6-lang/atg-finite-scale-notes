import ATG.Tensor

/-! Coordinate equivalence for tensor errors. Both errors live in the
same tensor product as the target, including when the price is optimized. -/
namespace ATG
open TensorProduct Finset Real
noncomputable section
variable {N : ℕ}

def realize (Z : Cube N → ℂ) : Out3 N :=
  ∑ p, Z p • ((basisVec p.1 ⊗ₜ[ℂ] basisVec p.2.1) ⊗ₜ[ℂ] basisVec p.2.2)

theorem realize_coeff (Z : Cube N → ℂ) : coeff3 N (realize Z) = Z := by
  funext p
  obtain ⟨i,j,k⟩ := p
  rw [realize,map_sum,Finset.sum_apply,sum_eq_single (i,j,k)]
  · simp [coeff3_pure,basis_apply]
  · rintro ⟨a,b,c⟩ _ h
    simp only [map_smul,Pi.smul_apply,coeff3_pure,basis_apply]
    split_ifs <;> simp_all
  · simp

def realize4 (Z : Hyper N → ℂ) : Out4 N :=
  ∑ p, Z p • (((basisVec p.1 ⊗ₜ[ℂ] basisVec p.2.1) ⊗ₜ[ℂ] basisVec p.2.2.1) ⊗ₜ[ℂ] basisVec p.2.2.2)

theorem realize4_coeff (Z : Hyper N → ℂ) : coeff4 N (realize4 Z) = Z := by
  funext p
  obtain ⟨i,j,k,l⟩ := p
  rw [realize4,map_sum,Finset.sum_apply,sum_eq_single (i,j,k,l)]
  · simp [coeff4_pure,basis_apply]
  · rintro ⟨a,b,c,d⟩ _ h
    simp only [map_smul,Pi.smul_apply,coeff4_pure,basis_apply]
    split_ifs <;> simp_all
  · simp

theorem diagonal_norm3 (N : ℕ) : ∑ w, ‖(diagonal3 N w : ℂ)‖^2 = (N:ℝ) := by
  simp only [Fintype.sum_prod_type,diagonal3,diag3]
  rw [sum_comm]
  simp only [apply_ite Int.cast, Int.cast_one, Int.cast_zero, apply_ite norm, norm_one,
    norm_zero,ite_pow,zero_pow (by decide : (2:ℕ) ≠ 0),one_pow]
  simp [ite_and]

theorem diagonal_norm4 (N : ℕ) : ∑ w, ‖(diagonal4 N w : ℂ)‖^2 = (N:ℝ) := by
  simp only [Hyper,Fintype.sum_prod_type,diagonal4,apply_ite Int.cast,Int.cast_one,Int.cast_zero,
    apply_ite norm,norm_one,norm_zero,ite_pow,zero_pow (by decide : (2:ℕ) ≠ 0),one_pow]
  simp [ite_and, Finset.sum_ite_irrel]
  rw [← show (∑ _i : Fin N, (1:ℝ)) = N by simp]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single i]
  · simp
  · intro j _ h; simp [h.symm]
  · simp

theorem tensor_norm3 (N : ℕ) :
    √(∑ p, ‖coeff3 N (shared3 N) p‖^2) = √N := by
  simp_rw [shared3_coeff]
  rw [diagonal_norm3]

theorem tensor_norm4 (N : ℕ) :
    √(∑ p, ‖coeff4 N (shared4 N) p‖^2) = √N := by
  simp_rw [shared4_coeff]
  rw [diagonal_norm4]

variable {M I : Type} [AddCommMonoid M] [Module ℂ M] [Fintype I]
    {b q : ℕ} {ε : ℝ} {noG : Bool}

def frob (c : M →ₗ[ℂ] (I → ℂ)) (Z : M) := √(∑ i, ‖c Z i‖^2)

def Admissible (c : M →ₗ[ℂ] (I → ℂ)) (Y Z : M) (b q : ℕ) (ε : ℝ) (noG : Bool) :=
  ∃ G L : M, Y = Z + G + L ∧
    (∀ i, ∃ u : ℤ, c Z i = (u:ℂ) / 2^b) ∧
    (∀ i, ∃ g : ℤ, c G i = (2:ℂ)^q * g) ∧ (noG = true → G = 0) ∧
    frob c L ≤ ε * frob c Y

theorem tensor_meets_iff {c : M →ₗ[ℂ] (I → ℂ)} (hc : Function.Bijective c)
    {Y : M} {D : I → ℤ} (hY : ∀ i, c Y i = (D i : ℂ)) (norm : frob c Y = √N) (he : 0 ≤ ε)
    (Z : M) : Admissible c Y Z b q ε noG ↔ Meets N b q ε noG D (c Z) := by
  rw [meets_iff he]
  constructor
  · rintro ⟨G,L,decomp,grid,div,hg,hl⟩
    choose u hu using grid
    choose g h using div
    rw [norm] at hl
    refine ⟨u,fun i => 2^q*g i,c L,hu,?_,fun i => dvd_mul_right _ _,?_,hl⟩
    · intro i
      rw [← hY i,decomp,map_add,map_add,Pi.add_apply,Pi.add_apply,h]
      push_cast
      rfl
    · intro h0
      funext i
      have t := (h i).symm
      rw [hg h0,map_zero,Pi.zero_apply] at t
      change 2^q*g i = (0:ℤ)
      exact_mod_cast t
  · rintro ⟨u,g,l,hu,h,d,h0,hL⟩
    obtain ⟨G,hG⟩ := hc.2 (fun i => (g i : ℂ))
    obtain ⟨L,hl⟩ := hc.2 l
    refine ⟨G,L,hc.1 ?_,fun i => ⟨u i,hu i⟩,?_,?_,?_⟩
    · funext i
      rw [hY,map_add,map_add,Pi.add_apply,Pi.add_apply,hG,hl]
      exact h i
    · intro i
      obtain ⟨w,hw⟩ := d i
      refine ⟨w,?_⟩
      rw [hG]; change (g i : ℂ) = _
      exact_mod_cast hw
    · intro t
      apply hc.1
      rw [map_zero,hG,h0 t]
      funext i
      simp
    · rw [norm,frob,hl]
      exact hL

theorem admissible_three (he : 0 ≤ ε) (Z : Out3 N) :
    Admissible (coeff3 N) (shared3 N) Z b q ε noG ↔
      Meets N b q ε noG (diagonal3 N) (coeff3 N Z) :=
  tensor_meets_iff (M := Out3 N) (I := Cube N) (N := N) (c := coeff3 N) (Y := shared3 N)
    ⟨coeff3_inj N,fun x => ⟨realize x,realize_coeff x⟩⟩
    (shared3_coeff N) (tensor_norm3 N) he Z

theorem admissible_four (he : 0 ≤ ε) (Z : Out4 N) :
    Admissible (coeff4 N) (shared4 N) Z b q ε noG ↔
      Meets N b q ε noG (diagonal4 N) (coeff4 N Z) :=
  tensor_meets_iff (M := Out4 N) (I := Hyper N) (N := N) (c := coeff4 N) (Y := shared4 N)
    ⟨coeff4_inj N,fun x => ⟨realize4 x,realize4_coeff x⟩⟩
    (shared4_coeff N) (tensor_norm4 N) he Z

theorem no_errors {c : M →ₗ[ℂ] (I → ℂ)} (hc : Function.Injective c)
    {Y Z : M} {D : I → ℤ} (hY : ∀ i, c Y i = (D i : ℂ)) :
    Admissible c Y Z b q 0 true ↔ Z = Y := by
  constructor
  · rintro ⟨G,L,eq,_,_,hg,hl⟩
    have hs : ∑ i, ‖c L i‖^2 = 0 := by
      apply le_antisymm _ (sum_nonneg (fun _ _ => sq_nonneg _))
      rw [frob,zero_mul,sqrt_le_iff] at hl
      simpa using hl.2
    have l : L = 0 := by
      apply hc
      rw [map_zero]
      funext i
      simpa using (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖c L i‖)).mp hs i (mem_univ i)
    simpa only [hg rfl,l,add_zero] using eq.symm
  · rintro rfl
    refine ⟨0,0,by simp,?_,fun _ => ⟨0,by simp⟩,fun _ => rfl,by simp [frob]⟩
    intro i
    refine ⟨D i * 2^b,?_⟩
    rw [hY]
    push_cast
    field_simp
