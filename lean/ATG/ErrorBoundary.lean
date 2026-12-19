import ATG.TailCost
import ATG.Correlation

namespace ATG
open Finset Real
noncomputable section

def weightedTree {N : ℕ} (w : V N) : Tri (Fin N) N N 1 :=
  {tree N with left := fun a i k => w a * (tree N).left a i k}

theorem weighted_coeff {N : ℕ} (w : V N) (p : Cube N) :
    coeff3 N (weightedTree w).maps.output p = w p.1 * (diagonal3 N p : ℂ) := by
  rw [Maps3.coeff,Tri.maps_rows]
  obtain ⟨a,b,c⟩ := p
  have e : (weightedTree w).value a b c = w a * (tree N).value a b c := by
    simp only [Tri.value,weightedTree,mul_sum,mul_assoc]
  rw [Tri.array,e,exact_tree]
  simp [diagonal3,diag3]

theorem threshold_example {N b : ℕ} (q : ℕ) {ε : ℝ} (he : 0 ≤ ε)
    (h : 1 ≤ (2:ℝ)^(2*b)*ε^2) :
    retain N b ε = 0 ∧
    ∃ t : Maps3 N N N 1, ∃ L : Out3 N,
      shared3 N = t.output + 0 + L ∧
      (∀ i : Fin N, coeff3 N L (i,i,i) = 1/(2:ℂ)^b ∧ coeff3 N L (i,i,i) ≠ 0) ∧
      frob (coeff3 N) L ≤ ε*√N ∧
      Admissible (coeff3 N) (shared3 N) t.output b q ε true := by
  have nz : (2:ℂ)^b ≠ 0 := pow_ne_zero _ (by norm_num)
  have hε : 1/(2:ℝ)^b ≤ ε := by
    rw [div_le_iff₀' (by positivity)]
    rw [← sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1) (by positivity)]
    rwa [one_pow,mul_pow,← pow_mul,Nat.mul_comm b 2]
  let t := (weightedTree (fun _ : Fin N => 1 - 1/(2:ℂ)^b)).maps
  let L := (1/(2:ℂ)^b) • shared3 N
  have hL (p : Cube N) : coeff3 N L p = 1/(2:ℂ)^b * (diagonal3 N p : ℂ) := by
    simp only [L,map_smul,Pi.smul_apply,smul_eq_mul,shared3_coeff]
  have dec : shared3 N = t.output + 0 + L := by
    apply coeff3_inj
    funext p
    rw [add_zero,map_add,Pi.add_apply,shared3_coeff,hL]
    unfold t
    rw [weighted_coeff]
    ring
  have bd : frob (coeff3 N) L ≤ ε*√N := by
    have e : ∑ i, ‖coeff3 N L i‖^2 =
        (1/(2:ℝ)^b)^2 * ∑ i, ‖(diagonal3 N i : ℂ)‖^2 := by
      simp [hL,norm_pow,mul_pow,mul_sum]
    rw [frob,e,diagonal_norm3,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
    exact mul_le_mul_of_nonneg_right hε (Real.sqrt_nonneg _)
  refine ⟨Nat.ceil_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
    (Nat.cast_nonneg _)),t,L,dec,?_,bd,0,L,dec,?_,?_,fun _ => rfl,?_⟩
  · intro i
    simp [hL,diagonal3,diag3,nz]
  · intro p
    refine ⟨((2:ℤ)^b-1)*diagonal3 N p,?_⟩
    unfold t
    rw [weighted_coeff]
    push_cast
    field_simp
  · intro i; exact ⟨0,by simp⟩
  · rwa [show frob (coeff3 N) (shared3 N) = √N from tensor_norm3 N]

theorem congruence_breaks_distance (k : ℕ) :
    ∃ t : Maps3 2 2 2 1, ∃ G : Out3 2, shared3 2 = t.output + G + 0 ∧
      (∀ p, ∃ g : ℤ, coeff3 2 G p = (2:ℂ)*g) ∧
      2*(k:ℝ)+2 ≤ frob (coeff3 2) G ∧
      Admissible (coeff3 2) (shared3 2) t.output 0 1 0 false ∧
      t.output ≠ 0 ∧ cosineSq (coeff3 2 t.output) = 0 := by
  let u : Fin 2 → ℤ := fun i => if i = 0 then -(k:ℤ) else k+1
  let w : V 2 := fun i => 1-2*(u i : ℂ)
  let t := (weightedTree w).maps
  let G := shared3 2 - t.output
  have dec : shared3 2 = t.output + G + 0 := by unfold G; abel
  have err (p : Cube 2) : coeff3 2 G p = (2:ℂ)*↑(u p.1 * diagonal3 2 p) := by
    rw [show G = _ from rfl,map_sub,Pi.sub_apply,shared3_coeff]
    unfold t
    rw [weighted_coeff]
    unfold w
    push_cast
    ring
  refine ⟨t,G,dec,fun p => ⟨_,err p⟩,?_,⟨G,0,dec,?_,?_,by simp,by simp [frob]⟩,?_,?_⟩
  · have b := PiLp.norm_apply_le (WithLp.toLp 2 (coeff3 2 G) : EuclideanSpace ℂ (Cube 2))
      (1,1,1)
    rw [WithLp.ofLp_toLp,EuclideanSpace.norm_eq,WithLp.ofLp_toLp,err] at b
    norm_num [u,diagonal3,diag3,norm_mul,Complex.norm_intCast] at b
    unfold frob
    rw [show (k:ℂ) + 1 = ((k+1 : ℕ) : ℂ) by push_cast; rfl,Complex.norm_natCast] at b
    push_cast at b
    linarith
  · intro p
    refine ⟨(1-2*u p.1)*diagonal3 2 p,?_⟩
    simp [t,weighted_coeff,w]
  · intro p
    exact ⟨_,by rw [pow_one]; exact err p⟩
  · intro e
    have h := weighted_coeff w (0,0,0)
    change coeff3 2 t.output (0,0,0) = _ at h
    rw [e,map_zero,Pi.zero_apply] at h
    have r := congrArg Complex.re h
    norm_num [w,u,diagonal3,diag3] at r
    linarith
  · have h : inner ℂ (diagVec 2) (WithLp.toLp 2 (coeff3 2 t.output)) = 0 := by
      simp [PiLp.inner_apply,diagVec,Fintype.sum_prod_type,Fin.sum_univ_two,
        t,weighted_coeff,w,u,diagonal3,diag3,RCLike.inner_apply]
      ring
    simp [cosineSq,h]
