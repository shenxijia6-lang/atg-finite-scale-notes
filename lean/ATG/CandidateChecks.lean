import ATG.Endpoint
import ATG.Effective
import ATG.CutRank

/-! Numerical claims accompanying candidates 3 and 4. -/
namespace ATG
open Finset Real
noncomputable section

theorem collinear_exact {m K : ℕ} (hm : 2 ≤ m) (hK : 2 ≤ K) {q : ℕ} (hq : 1 ≤ q) :
    F3 (1/2) true (m*K) m 0 q 0 0 = B K := by
  have hp : 0 < m := by omega
  have hn : 0 < m*K := Nat.mul_pos hp (by omega)
  have ha : (0:ℝ) < 1/2 := by norm_num
  have hb : (1:ℝ)/2 < 1 := by norm_num
  rw [F3_eq ha hb hn hp (le_refl _) zero_lt_one,
    effective_zero ha hb hn hp hq (le_refl _) zero_lt_one,
    effective,exact_size,block,Nat.cast_mul,mul_div_cancel_left₀ _
      (show (m:ℝ) ≠ 0 by positivity),Nat.ceil_natCast]

def halfMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![1,1/2;2,1]
def evenEntry : Matrix (Fin 2) (Fin 2) ℂ := !![0,0;-2,0]
def halfEntry : Matrix (Fin 2) (Fin 2) ℂ := !![0,-1/2;0,0]

theorem half_matrix_rank : halfMatrix.rank = 1 := by
  apply le_antisymm
  · have f : ∀ i j : Fin 2, halfMatrix i j = ∑ _k : Fin 1,
        (if i = 0 then (1:ℂ) else 2) * (if j = 0 then 1 else 1/2) := by
      intro i j
      fin_cases i <;> fin_cases j <;> norm_num [halfMatrix]
    simpa using rank_factor halfMatrix
      (fun i (_k : Fin 1) => if i = 0 then 1 else 2)
      (fun _k j => if j = 0 then 1 else 1/2) f
  · apply mod_minor_rank _ (fun _ : Fin 1 => 0) (fun _ => 0)
    intro i j
    exact ⟨1,by simp [halfMatrix],by simp [Subsingleton.elim i j]⟩

theorem half_matrix_error :
    (1 : Matrix (Fin 2) (Fin 2) ℂ) = halfMatrix + evenEntry + halfEntry ∧
    (∀ i j, ∃ u : ℤ, halfMatrix i j = (u:ℂ)/2) ∧
    (∀ i j, ∃ g : ℤ, evenEntry i j = (2:ℂ)*g) ∧
    (∀ i j, halfEntry i j ≠ 0 ↔ i = 0 ∧ j = 1) ∧
    √(∑ i, ∑ j, ‖halfEntry i j‖^2) = 1/2 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.one_apply,halfMatrix,evenEntry,halfEntry]
  · intro i j
    refine ⟨(!![2,1;4,2] : Matrix (Fin 2) (Fin 2) ℤ) i j,?_⟩
    fin_cases i <;> fin_cases j <;> norm_num [halfMatrix]
  · intro i j
    refine ⟨(!![0,0;-1,0] : Matrix (Fin 2) (Fin 2) ℤ) i j,?_⟩
    fin_cases i <;> fin_cases j <;> norm_num [evenEntry]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [halfEntry]
  · rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num : (0:ℝ) < 1/2)]
    norm_num [halfEntry,Fin.sum_univ_two]

def halfBudget (N : ℕ) : ℝ := 1/(2*√N)

theorem half_budget {N : ℕ} (hn : 1 ≤ N) :
    0 ≤ halfBudget N ∧ halfBudget N < 1 ∧ halfBudget N * √N = 1/2 ∧
    retain N 1 (halfBudget N) = N-1 ∧ retain N 0 (halfBudget N) = N := by
  have h : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hp : 0 < (N:ℝ) := by linarith
  have hs : 1 ≤ √(N:ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have e : halfBudget N ^ 2 * N = 1/4 := by
    rw [halfBudget,div_pow,mul_pow,Real.sq_sqrt hp.le]
    field_simp
    ring
  refine ⟨by unfold halfBudget; positivity,?_,?_,?_,?_⟩
  · rw [halfBudget,div_lt_iff₀ (by positivity)]
    linarith
  · unfold halfBudget; field_simp
  · rw [retain,show (1-(2:ℝ)^(2*1)*halfBudget N^2)*N = ((N-1:ℕ) : ℝ) by
      rw [Nat.cast_sub hn]; push_cast; linarith,Nat.ceil_natCast]
  · rw [retain,Nat.ceil_eq_iff (by omega)]
    rw [Nat.cast_sub hn]; push_cast
    norm_num
    constructor <;> linarith

theorem half_size :
    retain 3 1 (halfBudget 3) = 2 ∧ retain 3 0 (halfBudget 3) = 3 ∧
    2 ≤ retain 3 1 (halfBudget 3) ∧
    (∀ N, 1 ≤ N → 2 ≤ retain N 1 (halfBudget N) → 3 ≤ N) := by
  obtain ⟨_,_,_,h,g⟩ := half_budget (show 1 ≤ 3 by decide)
  refine ⟨h,g,h.ge,?_⟩
  intro N hn hp
  rw [(half_budget hn).2.2.2.1] at hp
  omega

theorem equal_block_witness (m K : ℕ) :
    ∃ f : Fin (m*K) → Fin m, (∀ i, (univ.filter fun j => f j = i).card = K) ∧
      ∃ t : Fin m → Maps3 (m*K) K K 1, (∑ i, (t i).output) = shared3 (m*K) ∧
        cost3 (1/2) 0 K K 1 = B K ∧
        ∀ i j k l, coeff3 (m*K) (t i).output (j,k,l) =
          if f j = i ∧ j = l ∧ k = l then 1 else 0 := by
  let e : Fin (m*K) ≃ Fin m × Fin K := finProdFinEquiv.symm
  let f : Fin (m*K) → Fin m := fun j => (e j).1
  let t := fun i => ((tree K).gate e (m*K) i).maps
  have h (i j k l) : coeff3 (m*K) (t i).output (j,k,l) =
      if f j = i ∧ j = l ∧ k = l then 1 else 0 := by
    rw [Maps3.coeff]
    unfold t
    rw [Tri.maps_rows,Tri.array,
      gate_value (exact_tree K) (fun _ _ _ _ => e.injective.eq_iff)]
    simp [f,ite_and,j.isLt]
  refine ⟨f,?_,t,?_,?_,h⟩
  · intro i
    let g : Fin K ↪ Fin (m*K) :=
      ⟨fun k => e.symm (i,k),fun _ _ h => congrArg Prod.snd (e.symm.injective h)⟩
    have E : (univ.filter fun j => f j = i) = univ.map g := by
      ext j
      simp only [mem_filter,mem_univ,true_and,mem_map]
      constructor
      · intro hi
        exact ⟨(e j).2,by change e.symm (i,_) = _; rw [← hi]; exact e.symm_apply_apply j⟩
      · rintro ⟨k,rfl⟩; simp [f,g]
    rw [E,card_map,card_fin]
  · apply coeff3_inj
    funext v
    obtain ⟨j,k,l⟩ := v
    simp [map_sum,Finset.sum_apply,h,shared3_coeff,diagonal3,diag3,ite_and]
  · rw [(tree_tensor K (1/2) 0).2.2,delta_zero (by norm_num) (by norm_num)]
    ring
