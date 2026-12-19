import ATG.DeletedExample

/-! The obstruction from singleton cuts is unchanged by arbitrary
invertible local reparametrizations, including changes of the bases. -/
namespace ATG
open Matrix Finset TensorProduct
noncomputable section

variable {X Y Z A B C : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype A] [Fintype B] [Fintype C]

omit [Fintype A] in
theorem flat_rank_bound (M : Matrix X Y ℂ) (N : Matrix A B ℂ)
    (l : X → A → ℂ) (r : Y → B → ℂ)
    (h : ∀ a b, N a b = ∑ i, ∑ j, M i j * l i a * r j b) : N.rank ≤ M.rank := by
  let L : Matrix A X ℂ := .of fun a i => l i a
  let R : Matrix Y B ℂ := .of r
  have e : N = L * (M * R) := by
    ext a b
    simp only [h,Matrix.mul_apply,L,R,Matrix.of_apply,mul_sum]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    ring
  rw [e]
  exact (rank_mul_le_right _ _).trans (rank_mul_le_left _ _)

variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    [DecidableEq B] [DecidableEq C]

omit [Fintype X] [DecidableEq X] in
theorem coordinates3_inj : Function.Injective (coordinates3 X Y Z) := by
  intro t v e
  apply (piScalarRight ℂ ℂ _ Z).injective
  funext k
  apply (piScalarRight ℂ ℂ (Vec X) Y).injective
  funext j i
  exact congrFun e (i,j,k)

theorem coordinate_expansion (T : Tensor3 X Y Z) :
    T = ∑ i, ∑ j, ∑ k, coordinates3 _ _ _ T (i,j,k) •
      ((basisVec i ⊗ₜ[ℂ] basisVec j) ⊗ₜ[ℂ] basisVec k) := by
  apply coordinates3_inj
  funext w
  obtain ⟨u,v,t⟩ := w
  simp [map_sum,Finset.sum_apply,coordinates3_pure,basis_apply,mul_ite]

variable (L : Vec X →ₗ[ℂ] Vec A) (M : Vec Y →ₗ[ℂ] Vec B) (R : Vec Z →ₗ[ℂ] Vec C)

omit [Fintype A] in
theorem coordinate_map (T : Tensor3 X Y Z) (a : A) (b : B) (c : C) :
    coordinates3 _ _ _ (TensorProduct.map (TensorProduct.map L M) R T) (a,b,c) =
      ∑ i, ∑ j, ∑ k, coordinates3 _ _ _ T (i,j,k) *
        (L (basisVec i) a * M (basisVec j) b * R (basisVec k) c) := by
  conv_lhs => rw [coordinate_expansion T]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_tmul,coordinates3_pure]

theorem cuts3_mono (T : Tensor3 X Y Z) :
    cuts3 (coordinates3 _ _ _ (TensorProduct.map (TensorProduct.map L M) R T)) ≤
      cuts3 (coordinates3 _ _ _ T) := by
  unfold cuts3
  refine ⟨?_,?_,?_⟩
  · apply flat_rank_bound _ _ (fun i => L (basisVec i))
      (fun j v => M (basisVec j.1) v.1 * R (basisVec j.2) v.2)
    rintro a ⟨b,c⟩
    simp only [Matrix.of_apply,coordinate_map,Fintype.sum_prod_type,mul_assoc]
  · apply flat_rank_bound _ _ (fun j => M (basisVec j))
      (fun i v => L (basisVec i.1) v.1 * R (basisVec i.2) v.2)
    rintro b ⟨a,c⟩
    simp only [Matrix.of_apply,coordinate_map,Fintype.sum_prod_type]
    rw [sum_comm]
    repeat' (apply sum_congr rfl; intro _ _)
    ring
  · apply flat_rank_bound _ _ (fun k => R (basisVec k))
      (fun j v => M (basisVec j.1) v.1 * L (basisVec j.2) v.2)
    rintro c ⟨b,a⟩
    simp only [Matrix.of_apply,coordinate_map,Fintype.sum_prod_type]
    rw [sum_comm]
    conv_lhs => arg 2; ext; rw [sum_comm]
    rw [sum_comm]
    repeat' (apply sum_congr rfl; intro _ _)
    ring

theorem cuts3_equiv (L : Vec X ≃ₗ[ℂ] Vec A) (M : Vec Y ≃ₗ[ℂ] Vec B)
    (R : Vec Z ≃ₗ[ℂ] Vec C) [DecidableEq A] (T : Tensor3 X Y Z) :
    cuts3 (coordinates3 _ _ _
      (TensorProduct.map (TensorProduct.map L.toLinearMap M.toLinearMap) R.toLinearMap T)) =
      cuts3 (coordinates3 _ _ _ T) := by
  refine le_antisymm (cuts3_mono _ _ _ _) ?_
  have h := cuts3_mono L.symm.toLinearMap M.symm.toLinearMap R.symm.toLinearMap
    (TensorProduct.map (TensorProduct.map L.toLinearMap M.toLinearMap) R.toLinearMap T)
  have hl : L.symm.toLinearMap.comp L.toLinearMap = LinearMap.id := by ext; simp
  have hm : M.symm.toLinearMap.comp M.toLinearMap = LinearMap.id := by ext; simp
  have hr : R.symm.toLinearMap.comp R.toLinearMap = LinearMap.id := by ext; simp
  simpa only [TensorProduct.map_map,← TensorProduct.map_comp,
    hl,hm,hr,TensorProduct.map_id,LinearMap.id_apply] using h

open scoped Classical in
theorem deleted_no_isomorphism {I : Type} [Fintype I] (d : I → ℕ) (a b c : I → Prop)
    (hd : ∀ i, 0 < d i) (cover : ∀ i, a i ∨ b i ∨ c i)
    (L : Vec (ReadAt d a) ≃ₗ[ℂ] V 2) (M : Vec (ReadAt d b) ≃ₗ[ℂ] Vec BinaryPair)
    (R : Vec (ReadAt d c) ≃ₗ[ℂ] V 2) :
    TensorProduct.map (TensorProduct.map L.toLinearMap M.toLinearMap) R.toLinearMap
      (independentProduct d a b c) ≠ deletedTree := by
  intro e
  have h := cuts3_equiv L M R (independentProduct d a b c)
  rw [e] at h
  exact deletedTree_not_independent d a b c hd cover h.symm
