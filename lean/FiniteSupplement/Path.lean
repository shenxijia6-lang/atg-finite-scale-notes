import FiniteSupplement.Slices
import ATG.WordExact

/-! Supplement, (7). Only a single exact restriction at the stated heights.
The eight companion modules use natural logarithms. The prices below are in bits. -/
namespace ATG.FiniteSupplement
open Filter Topology Real
noncomputable section

theorem exact_price_iff {a h C : ℝ} {N : ℕ} :
    C ∈ exactPrices3 a h N 1 ↔
      ∃ x y z, ATGSupplement.Single N x y z ∧ cost3 a h x y z = C := by
  constructor
  · rintro ⟨s, hs, T, he, ⟨i, hi⟩, _⟩
    have e : s = 1 := by have := i.isLt; omega
    subst s
    rw [Fin.sum_univ_one] at he
    rw [Subsingleton.elim i (0 : Fin 1)] at hi
    exact ⟨_, _, _, single_of_maps _ (T 0).pos he, hi⟩
  · rintro ⟨x,y,z,hf,rfl⟩
    obtain ⟨p,T,e⟩ := single_iff.mp hf
    refine ⟨1, le_rfl, fun _ => ⟨x,y,z,p,T⟩, ?_, ⟨⟨0,rfl⟩,?_⟩⟩
    · rwa [Fin.sum_univ_one]
    · rintro _ ⟨_,rfl⟩
      exact le_rfl

theorem path_geometry (n : ℕ) :
    halfDelta n = (2 : ℝ)^(-(n:ℝ)/2) ∧
    delta (1/2) (halfHeight n) = halfDelta n ∧
    side (1/2) (halfHeight n) = 1/2 + 1/√((2:ℝ)^n) ∧
    B (2^n) = n := by
  obtain ⟨hd,hs⟩ := half_sequence n
  refine ⟨?_,hd,?_,?_⟩
  · unfold halfDelta
    rw [← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    ring
  · rw [delta, show (1:ℝ) - 1/2 = 1/2 by norm_num] at hd
    linarith
  · rw [B_pow,B_two,mul_one]

/-- The tree bound is attained. The width conclusion is for *each*
competitor costing at most the displayed value. -/
theorem path_minimum (n : ℕ) (hn : 16 ≤ n) :
    let N := 2^n
    let C := (1+2*halfDelta n)*n
    IsLeast (exactPrices3 (1/2) (halfHeight n) N 1) C ∧
      ∀ x y z, ATGSupplement.Single N x y z →
        cost3 (1/2) (halfHeight n) x y z ≤ C → x=N ∧ y=N ∧ z=1 := by
  dsimp only
  obtain ⟨feas,treePrice,uniq⟩ := ATGSupplement.question_five n hn
  obtain ⟨_,_,side_eq,bits_eq⟩ := path_geometry n
  have tr : cost3 (1/2) (halfHeight n) (2^n) (2^n) 1 = (1+2*halfDelta n)*n := by
    rw [(tree_tensor _ _ _).2.2,(half_sequence n).1,bits_eq]
  have test (x y z : ℕ) (hf : ATGSupplement.Single (2^n) x y z)
      (hc : cost3 (1/2) (halfHeight n) x y z ≤ (1+2*halfDelta n)*n) :
      x=2^n ∧ y=2^n ∧ z=1 := by
    rw [← tr] at hc
    have scaled := mul_le_mul_of_nonneg_right hc ln2pos.le
    rw [cost_units, cost_units, show (1:ℝ)-1/2=1/2 by norm_num, side_eq, treePrice] at scaled
    exact uniq x y z hf scaled
  refine ⟨⟨exact_price_iff.mpr ⟨_,_,_,feas,tr⟩,?_⟩,test⟩
  intro C hC
  obtain ⟨x,y,z,hf,rfl⟩ := exact_price_iff.mp hC
  by_contra! hc
  obtain ⟨rfl,rfl,rfl⟩ := test x y z hf hc.le
  exact hc.ne tr

theorem path_formula (n : ℕ) (hn : 16 ≤ n) :
    let F := exactF (1/2) (halfHeight n) (2^n) 1
    F = (1+2*halfDelta n)*n ∧ (F-n)/(halfDelta n*n) = 2 := by
  have e := (path_minimum n hn).1.csInf_eq
  have hp : 0 < halfDelta n := by rw [(half_sequence n).2]; positivity
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  dsimp only [exactF]
  rw [e]
  refine ⟨rfl,?_⟩
  apply (div_eq_iff (mul_pos hp np).ne').mpr
  ring

/-- Back on the original repeated binary alphabet. The grid is redundant
for exact equality, as expressed by exact_domain3. -/
theorem path_words (n : ℕ) (hn : 16 ≤ n) :
    let hd : 1 ≤ 2 := by decide
    let P := trianglePlacement (by norm_num : (0:ℝ)<1/2) (by norm_num : (1:ℝ)/2<1) (halfHeight n)
    IsLeast (powerMaximum hd n P true 1 0 1 0) ((1+2*halfDelta n)*n) ∧
      wordExact hd n (2^n) (2^n) 1 ∧
      ∀ x y z, wordExact hd n x y z →
        cost3 (1/2) (halfHeight n) x y z ≤ (1+2*halfDelta n)*n →
        x=2^n ∧ y=2^n ∧ z=1 := by
  dsimp only
  rw [power_three, exact_domain3]
  have h := path_minimum n hn
  refine ⟨h.1, (wordExact_iff _ _).mpr ?_, ?_⟩
  · obtain ⟨⟨a,b,c⟩,e⟩ := single_iff.mp (ATGSupplement.question_five n hn).1
    exact ⟨a,b,c,e⟩
  · intro x y z he
    obtain ⟨a,b,c,e⟩ := (wordExact_iff _ _).mp he
    exact h.2 x y z (single_iff.mpr ⟨⟨a,b,c⟩,e⟩)

theorem path_limit :
    Tendsto (fun n : ℕ => (exactF (1/2) (halfHeight n) (2^n) 1 - B (2^n)) /
      (halfDelta n * B (2^n))) atTop (𝓝 2) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 16] with n hn
  rw [(path_geometry n).2.2.2]
  exact (path_formula n hn).2.symm

theorem not_matching : ¬ matchingQuestion := by
  intro h
  have e : (2:ℝ) = 3/2 := tendsto_nhds_unique path_limit h
  norm_num at e

end
end ATG.FiniteSupplement
