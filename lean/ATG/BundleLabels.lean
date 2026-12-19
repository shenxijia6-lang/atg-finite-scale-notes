import ATG.TriangleWires

/-! Group arbitrary input labels according to their reader sets.
The tag of a label is independent of the site, even when the original
list is interleaved and the widths are all different. -/
namespace ATG
open Finset
open scoped Classical
noncomputable section

variable {S : Type} {Y U : LabelFamily S}

def LabelFamily.widthAt (Y : LabelFamily S) (R : Finset S) :=
  ∏ i : {i // Y.readers i = R}, Y.d i

theorem LabelFamily.width_pos (Y : LabelFamily S) (R : Finset S) : 0 < Y.widthAt R :=
  Finset.prod_pos fun i _ => Y.pos i.val

theorem LabelFamily.width_one (Y : LabelFamily S) (R : Finset S) :
    Y.widthAt R = 1 ↔ ∀ i, Y.readers i = R → Y.d i = 1 := by
  constructor
  · intro e i hi
    have h : Y.d i ∣ Y.widthAt R :=
      dvd_prod_of_mem (fun j : {j // Y.readers j = R} => Y.d j) (mem_univ ⟨i,hi⟩)
    rw [e] at h
    exact Nat.eq_one_of_dvd_one h
  · intro e
    exact prod_eq_one fun i _ => e i.val i.property

structure Bundling (Y U : LabelFamily S) where
  tag : Fin Y.count → Fin U.count
  same : ∀ i, Y.readers i = U.readers (tag i)
  width : ∀ j, (∏ i : {i // tag i = j}, Y.d i) = U.d j

def Bundling.byReaders (w : Y.wires)
    (all : ∀ R : Finset S, R.card = 2 → ∃ j, U.readers j = R)
    (inj : Function.Injective U.readers)
    (d : ∀ j, U.d j = Y.widthAt (U.readers j)) : Bundling Y U := by
  choose f h using fun i => all (Y.readers i) (w i)
  refine ⟨f,fun i => (h i).symm,?_⟩
  intro j
  have eq (i : Fin Y.count) : f i = j ↔ Y.readers i = U.readers j := by
    rw [← h i,inj.eq_iff]
  rw [d,LabelFamily.widthAt]
  exact Fintype.prod_equiv (Equiv.subtypeEquivRight eq) _ _ (fun _ => rfl)

variable (g : Bundling Y U)

def Bundling.pack (j : Fin U.count) :
    (∀ i : {i // g.tag i = j}, Fin (Y.d i)) ≃ Fin (U.d j) :=
  (coalesce (fun i : {i // g.tag i = j} => Y.d i)).trans (finCongr (g.width j))

def Bundling.globalIndex : Y.Choices ≃ U.Choices where
  toFun v j := g.pack j (fun i => v i.val)
  invFun u i := (g.pack (g.tag i)).symm (u (g.tag i)) ⟨i,rfl⟩
  left_inv v := by funext i; simp only [Equiv.symm_apply_apply]
  right_inv u := by
    funext j
    apply (g.pack j).symm.injective
    rw [Equiv.symm_apply_apply]
    funext i
    obtain ⟨i,rfl⟩ := i
    rfl

theorem Bundling.reads {s : S} {i : Fin Y.count} {j : Fin U.count} (e : g.tag i = j) :
    s ∈ Y.readers i ↔ s ∈ U.readers j := by rw [g.same,e]

def Bundling.localIndex (s : S) : Y.localAt s ≃ U.localAt s where
  toFun v j := g.pack j (fun i => v ⟨i.val,(g.reads i.property).mpr j.property⟩)
  invFun u i := (g.pack (g.tag i)).symm (u ⟨g.tag i,(g.reads rfl).mp i.property⟩) ⟨i,rfl⟩
  left_inv v := by funext i; simp only [Equiv.symm_apply_apply]
  right_inv u := by
    funext j
    apply (g.pack j).symm.injective
    rw [Equiv.symm_apply_apply]
    funext i
    obtain ⟨j,hj⟩ := j
    obtain ⟨i,e⟩ := i
    change g.tag i = j at e
    subst j
    rfl

theorem Bundling.commutes (v : Y.Choices) (s : S) :
    g.localIndex s (Y.entries v s) = U.entries (g.globalIndex v) s := rfl


variable [Fintype S] {I : S → Type}

omit [Fintype S] in
theorem Bundling.cost (g : Bundling Y U) (P : S ↪ Plane) : Y.weight P = U.weight P := by
  rw [LabelFamily.weight,← Fintype.sum_fiberwise g.tag]
  apply sum_congr rfl
  intro j _
  let d := semi (convexHull ℝ (P '' (U.readers j : Set S)))
  have r (i : {i // g.tag i = j}) : Y.weights P i = d * B (Y.d i) := by
    rw [LabelFamily.weights,g.same i,i.property]
  simp_rw [r]
  exact (parallel_cost (fun i : {i // g.tag i = j} => Y.d i) (fun i => Y.pos i.val) d).trans
    (congrArg (fun m => d * B m) (g.width j))

theorem Bundling.tensor_map (g : Bundling Y U) :
    atSites (fun s => (renameBasis (g.localIndex s)).toLinearMap) Y.tensor = U.tensor := by
  rw [Y.expand,U.expand,← Equiv.sum_comp g.globalIndex,map_sum]
  apply sum_congr rfl
  intro v _
  simp only [atSites,PiTensorProduct.map_tprod,LinearEquiv.coe_coe,rename_column,g.commutes]

theorem Bundling.forward (g : Bundling Y U)
    (A : ∀ s, Vec (Y.localAt s) →ₗ[ℂ] Vec (I s)) :
    atSites (fun s => (A s).comp (renameBasis (g.localIndex s).symm).toLinearMap) U.tensor =
      atSites A Y.tensor := by
  rw [Y.expand,U.expand,← Equiv.sum_comp g.globalIndex,map_sum,map_sum]
  apply sum_congr rfl
  intro v _
  simp only [atSites,PiTensorProduct.map_tprod,LinearMap.comp_apply,LinearEquiv.coe_coe,
    rename_column,← g.commutes,Equiv.symm_apply_apply]

theorem Bundling.backward (g : Bundling Y U)
    (A : ∀ s, Vec (U.localAt s) →ₗ[ℂ] Vec (I s)) :
    atSites (fun s => (A s).comp (renameBasis (g.localIndex s)).toLinearMap) Y.tensor =
      atSites A U.tensor := by
  rw [← g.tensor_map,atSites,atSites,atSites,← LinearMap.comp_apply,← PiTensorProduct.map_comp]

theorem Bundling.restrictions (g : Bundling Y U) (X : SiteTensor I) :
    (∃ A : ∀ s, Vec (Y.localAt s) →ₗ[ℂ] Vec (I s), atSites A Y.tensor = X) ↔
    (∃ A : ∀ s, Vec (U.localAt s) →ₗ[ℂ] Vec (I s), atSites A U.tensor = X) := by
  constructor
  · rintro ⟨A,rfl⟩
    exact ⟨_,g.forward A⟩
  · rintro ⟨A,rfl⟩
    exact ⟨_,g.backward A⟩


variable {X Y Z : Type} [Fintype X] [Fintype Y] {N : ℕ}

def onIndices (f : X → Y) (L : Vec X →ₗ[ℂ] V N) : Vec Y →ₗ[ℂ] V N :=
  fromColumns (Function.extend f (fun i => L (basisVec i)) (fun _ => 0))

theorem onIndices_basis {f : X → Y} (h : Function.Injective f) (L : Vec X →ₗ[ℂ] V N)
    (i : X) : onIndices f L (basisVec (f i)) = L (basisVec i) := by
  rw [onIndices,columns_basis,h.extend_apply]
