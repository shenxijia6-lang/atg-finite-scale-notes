import ATG.TensorThree
import ATG.TensorFour

/-! The sparsity estimate refers to the original complex error, before
any replacement of errors by integer numerators. -/
namespace ATG
open Finset Real
noncomputable section

variable {b q N R : ℕ} {ε : ℝ} {I : Type} [Fintype I]

def errorSupport (L : I → ℂ) := univ.filter fun i => L i ≠ 0

theorem grid_details (Y : I → ℤ) (Z G L : I → ℂ) (first : I → Fin N)
    (hq : 1 ≤ q) (sum : ∀ i, (Y i : ℂ) = Z i + G i + L i)
    (grid : ∀ i, ∃ u : ℤ, Z i = (u:ℂ) / 2^b)
    (err : ∀ i, ∃ g : ℤ, G i = (2:ℂ)^q*g)
    (budget : √(∑ i, ‖L i‖^2) ≤ ε * √N) :
    (∀ i, L i ≠ 0 → 1/(2:ℝ)^b ≤ ‖L i‖) ∧
    (errorSupport L).card ≤ ⌊(2:ℝ)^(2*b)*ε^2*N⌋₊ ∧
    ∃ f : Fin (retain N b ε) ↪ Fin N, ∀ i, first i ∈ Set.range f →
      L i = 0 ∧ ∃ t : ℤ, Z i = (t:ℂ) ∧ t ≡ Y i [ZMOD 2] := by
  choose U hu using grid
  choose g hg using err
  let E := fun i => (2:ℤ)^q*g i
  let l := fun i => (2:ℤ)^b*Y i - (U i + 2^b*E i)
  have nz : (2:ℂ)^b ≠ 0 := pow_ne_zero _ (by norm_num)
  have cast (i : I) : (l i : ℂ) = (2:ℂ)^b * L i := by
    unfold l E
    push_cast
    rw [sum,hg,hu,mul_add,mul_add,mul_div_cancel₀ _ nz]
    ring
  have nrm (i : I) : |(l i : ℝ)| = (2:ℝ)^b * ‖L i‖ := by
    simpa [Complex.norm_intCast,norm_mul,norm_pow] using congrArg norm (cast i)
  have nn (i : I) (hi : L i ≠ 0) : 1 ≤ |(l i : ℝ)| := by
    have h : l i ≠ 0 := by
      intro e
      have t := cast i
      rw [e,Int.cast_zero] at t
      exact mul_ne_zero nz hi t.symm
    exact_mod_cast (show (1:ℤ) ≤ |l i| by have := abs_pos.mpr h; omega)
  have energy : ∑ i, (l i : ℝ)^2 ≤ (2:ℝ)^(2*b) * ε^2 * N := by
    have e : ∑ i, (l i : ℝ)^2 = (2:ℝ)^(2*b) * ∑ i, ‖L i‖^2 := by
      rw [mul_sum]
      apply sum_congr rfl; intro i _
      rw [← sq_abs,nrm,mul_pow,← pow_mul,Nat.mul_comm b 2]
    rw [e,mul_assoc,mul_le_mul_iff_right₀ (by positivity)]
    have t := (sqrt_le_iff.mp budget).2
    rwa [mul_pow,sq_sqrt (by positivity)] at t
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [div_le_iff₀' (by positivity),← nrm]
    exact nn i hi
  · apply Nat.le_floor
    calc
      _ = ∑ _i ∈ errorSupport L, (1:ℝ) := by simp
      _ ≤ ∑ i ∈ errorSupport L, (l i : ℝ)^2 := by
        apply sum_le_sum
        intro i hi
        rw [← sq_abs]
        nlinarith [nn i (mem_filter.mp hi).2]
      _ ≤ ∑ i, (l i : ℝ)^2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := energy
  · obtain ⟨S,hs,hS⟩ := project first Y U E l hq (fun _ => (add_sub_cancel _ _).symm)
      (fun _ => dvd_mul_right _ _) energy
    let e := (equivFinOfCardEq hs).symm
    let f : Fin (retain N b ε) ↪ Fin N :=
      e.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))
    refine ⟨f,?_⟩
    rintro i ⟨a,ha⟩
    obtain ⟨h₀,t,ht,d⟩ := hS i (ha ▸ (e a).property)
    have t₀ := cast i
    rw [h₀,Int.cast_zero] at t₀
    refine ⟨(mul_eq_zero.mp t₀.symm).resolve_left nz,t,?_,d⟩
    rw [hu,ht]
    push_cast
    exact mul_div_cancel_left₀ _ nz

def keepLabels (f : Fin R ↪ Fin N) : V N →ₗ[ℂ] V R where
  toFun v i := v (f i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Maps3.projectTo {x y z : ℕ} (t : Maps3 N x y z) (f : Fin R ↪ Fin N) :
    Maps3 R x y z :=
  ⟨(keepLabels f).comp t.A,(keepLabels f).comp t.B,(keepLabels f).comp t.C⟩

theorem Maps3.project_coeff {x y z : ℕ} (t : Maps3 N x y z) (f : Fin R ↪ Fin N)
    (i j k : Fin R) :
    coeff3 R (t.projectTo f).output (i,j,k) = coeff3 N t.output (f i,f j,f k) := by
  rw [Maps3.coeff,Maps3.coeff]; rfl

theorem tensor_projection {m : ℕ} {x y z : Fin m → ℕ}
    (t : ∀ i, Maps3 N (x i) (y i) (z i)) (G L : Out3 N)
    (hq : 1 ≤ q) (sum : shared3 N = (∑ i, (t i).output) + G + L)
    (grid : ∀ p, ∃ u : ℤ, coeff3 N (∑ i, (t i).output) p = (u:ℂ) / 2^b)
    (err : ∀ p, ∃ g : ℤ, coeff3 N G p = (2:ℂ)^q*g)
    (budget : frob (coeff3 N) L ≤ ε * frob (coeff3 N) (shared3 N)) :
    let R := retain N b ε
    (∀ p, coeff3 N L p ≠ 0 → 1/(2:ℝ)^b ≤ ‖coeff3 N L p‖) ∧
    (errorSupport (coeff3 N L)).card ≤ ⌊(2:ℝ)^(2*b)*ε^2*N⌋₊ ∧
    (∃ f : Fin R ↪ Fin N, (∀ p : Cube N, p.1 ∈ Set.range f → coeff3 N L p = 0) ∧
      ∃ T : Cube R → ℤ, (∀ p, coeff3 R (∑ i, ((t i).projectTo f).output) p = (T p : ℂ)) ∧
      (∀ p, T p ≡ diagonal3 R p [ZMOD 2])) ∧
    R ≤ ∑ i, capacity (x i) (y i) (z i) := by
  unfold frob at budget
  rw [tensor_norm3] at budget
  obtain ⟨gap',count,f,hf⟩ := grid_details (diagonal3 N) _ _ _ Prod.fst hq
    (fun p => by rw [← shared3_coeff,sum,map_add,map_add,Pi.add_apply,Pi.add_apply])
    grid err budget
  intro R
  choose T hT hmod using fun p : Cube R =>
    (hf (f p.1,f p.2.1,f p.2.2) ⟨p.1,rfl⟩).2
  have e : ∀ p, coeff3 R (∑ i, ((t i).projectTo f).output) p = (T p : ℂ) := by
    intro p
    rw [← hT,map_sum,map_sum,Finset.sum_apply,Finset.sum_apply]
    exact sum_congr rfl (fun i _ => (t i).project_coeff f p.1 p.2.1 p.2.2)
  have d : ∀ p, T p ≡ diagonal3 R p [ZMOD 2] := by
    intro p
    simpa [diagonal3,diag3,f.injective.eq_iff] using hmod p
  exact ⟨gap',count,⟨f,fun p hp => (hf p hp).1,T,e,d⟩,
    tensor_budget (fun i => (t i).projectTo f) e d⟩

theorem tensor_projection_budget {m : ℕ} {x y z : Fin m → ℕ} {noG : Bool}
    (t : ∀ i, Maps3 N (x i) (y i) (z i)) (hq : 1 ≤ q)
    (adm : Admissible (coeff3 N) (shared3 N) (∑ i, (t i).output) b q ε noG) :
    retain N b ε ≤ ∑ i, capacity (x i) (y i) (z i) := by
  obtain ⟨G,L,sum,grid,err,_,budget⟩ := adm
  exact (tensor_projection t G L hq sum grid err budget).2.2.2
