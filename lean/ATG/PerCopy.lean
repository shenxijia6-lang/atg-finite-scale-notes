import ATG.FixedPoint

namespace ATG
open Filter Topology Real Finset
noncomputable section

structure Approximation (N b q : ℕ) where
  Z : Out3 N
  G : Out3 N
  L : Out3 N
  sum : shared3 N = Z + G + L
  grid : ∀ i, ∃ u : ℤ, coeff3 N Z i = (u:ℂ)/2^b
  divisible : ∀ i, ∃ g : ℤ, coeff3 N G i = (2:ℂ)^q*g

variable {a h : ℝ} {d N b q : ℕ}

theorem Approximation.coordinates (A : Approximation N b q) :
    ∃ U G : Cube N → ℤ,
      (∀ i, coeff3 N A.Z i = (U i:ℂ)/2^b) ∧
      (∀ i, (diagonal3 N i:ℂ) = coeff3 N A.Z i + (G i : ℂ) + coeff3 N A.L i) ∧
      (∀ i, 2^q ∣ G i) := by
  choose U hu using A.grid
  choose g hg using A.divisible
  refine ⟨U,fun i => 2^q*g i,hu,?_,fun _ => dvd_mul_right _ _⟩
  intro i
  rw [← shared3_coeff,A.sum,map_add,map_add,Pi.add_apply,Pi.add_apply,hg]
  push_cast
  rfl

theorem Approximation.nonzero (A : Approximation N b q) (hn : 1 ≤ N)
    (hq : 1 ≤ q) (hs : relError (coeff3 N A.L) < 1) : A.Z ≠ 0 := by
  obtain ⟨U,G,_,hg,hd⟩ := A.coordinates
  have h := output_nonzero hn hq hs hg hd
    (by rw [relError,div_mul_cancel₀ _ (by positivity : √(N:ℝ) ≠ 0)])
  intro e
  rw [e,map_zero] at h
  exact h rfl

variable {b q m k : ℕ → ℕ}

def approximationError (A : ∀ n, Approximation (d^n) (b n) (q n)) (n : ℕ) :=
  frob (coeff3 (d^n)) (A n).L / (frob (coeff3 d) (shared3 d))^n

theorem approximation_error_eq (A : ∀ n, Approximation (d^n) (b n) (q n)) (n : ℕ) :
    approximationError A n = relError (coeff3 (d^n) (A n).L) := by
  have power (n : ℕ) : √((d:ℝ)^n) = √(d:ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,Real.sqrt_mul (by positivity),ih,pow_succ]
  rw [approximationError,show frob (coeff3 d) (shared3 d) = √d from tensor_norm3 d,
    relError,Nat.cast_pow,power]
  rfl

def approximationValue (P : PlaneSpectrum a h)
    (A : ∀ n, Approximation (d^n) (b n) (q n)) (n : ℕ) :=
  spectrum P.points (coeff3 (d^n) (A n).Z)

theorem per_copy_triangle (P : PlaneSpectrum a h) (hd : 1 ≤ d)
    (external : ∀ᶠ n : ℕ in atTop, Comparison81 P (d^n))
    (A : ∀ n, Approximation (d^n) (b n) (q n))
    (hq : ∀ᶠ n in atTop, 1 ≤ q n)
    (ratio : Tendsto (fun n => (b n:ℝ)/q n) atTop (𝓝 0))
    (small : Tendsto (approximationError A) atTop (𝓝 0)) :
    PerCopyBound (Delta a h*B d) (approximationValue P A) ∧
    Delta a h*B d ≤ liminf (fun n => approximationValue P A n / n) atTop := by
  have e : FixedEstimate (Delta a h*B d) (triangleDiam a h) (Delta a h)
      (Fintype.card (Cube d)) b q (approximationError A) (approximationValue P A) := by
    filter_upwards [external,hq] with n ext qn
    obtain ⟨U,G,hu,hg,hg'⟩ := (A n).coordinates
    have f := comparison11_triangle P ext (Nat.pow_pos hd) qn hu hg hg'
    simp only [coord_bits,B_pow] at f
    simp only [approximation_error_eq,B_pow,coord_bits,approximationValue]
    intro t
    linarith [f t]
  have per := fixed_estimate_limit hq ratio small e
  refine ⟨per,per.real_liminf (isBoundedUnder_of_eventually_le
    (a := (Delta a h+delta a h)*B d) ?_)⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  have u := (le_max_right _ _).trans
    (excess_bound P.inhabited (Nat.pow_pos hd) (coeff3 (d^n) (A n).Z))
  rw [B_pow] at u
  rw [approximationValue,div_le_iff₀ (by positivity : (0:ℝ) < n)]
  linarith

theorem per_copy_maximum (P : PlaneSpectrum a h) (hd : 1 ≤ d)
    (external : ∀ᶠ n : ℕ in atTop, Comparison81 P (d^n))
    (A : ∀ n, Approximation (d^n) (b n) (q n))
    (hq : ∀ᶠ n in atTop, 1 ≤ q n)
    (ratio : Tendsto (fun n => (b n:ℝ)/q n) atTop (𝓝 0))
    (small : Tendsto (approximationError A) atTop (𝓝 0))
    (t : ∀ n, Fin (k n) → Term (d^n))
    (rep : ∀ᶠ n in atTop, k n ≤ m n ∧ (∑ i, (t n i).maps.output) = (A n).Z)
    (terms : Tendsto (fun n => B (m n) / (n:ℝ)) atTop (𝓝 0)) :
    ∃ loss : ℕ → ℝ, Tendsto (fun n => loss n/n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∃ i : Fin (k n),
        IsGreatest (Set.range (fun j => (t n j).cost a h)) ((t n i).cost a h) ∧
        n*(Delta a h*B d) - loss n ≤ (t n i).cost a h := by
  classical
  let C := fun n => sSup (Set.range (fun j => (t n j).cost a h))
  have per := (per_copy_triangle P hd external A hq ratio small).1
  have priced : ∀ᶠ n in atTop, approximationValue P A n ≤ C n + Delta a h * B (m n) ∧
      IsGreatest (Set.range (fun j => (t n j).cost a h)) (C n) := by
    filter_upwards [rep,hq,small.eventually (gt_mem_nhds zero_lt_one)] with n hn qn sn
    rw [approximation_error_eq] at sn
    have nz := (A n).nonzero (Nat.pow_pos hd) qn sn
    have hk : 1 ≤ k n := by
      by_contra! e
      haveI : IsEmpty (Fin (k n)) := ⟨fun i => by have := i.isLt; omega⟩
      exact nz (hn.2.symm.trans (by simp))
    haveI : NeZero (k n) := ⟨(show 0 < k n from hk).ne'⟩
    obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => (t n j).cost a h) univ_nonempty
    have top : IsGreatest (Set.range (fun j => (t n j).cost a h)) ((t n i).cost a h) :=
      ⟨⟨i,rfl⟩,by rintro _ ⟨j,rfl⟩; exact hi j (mem_univ _)⟩
    have c : C n = (t n i).cost a h := top.csSup_eq
    rw [c,approximationValue,← hn.2]
    exact ⟨sum_spectrum_price P (t n) hk hn.1 (fun j => hi j (mem_univ _)),top⟩
  obtain ⟨loss,o,ev⟩ := per.maximum (priced.mono fun _ h => h.1) terms
  refine ⟨loss,o,?_⟩
  filter_upwards [priced,ev] with n hn e
  obtain ⟨i,hi⟩ := hn.2.1
  change (t n i).cost a h = C n at hi
  refine ⟨i,?_⟩
  rw [hi]
  exact ⟨hn.2,e⟩
