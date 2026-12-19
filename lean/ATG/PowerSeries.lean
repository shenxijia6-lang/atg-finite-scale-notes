import ATG.ModTwoOutput

/-! Summing over the exponent at each variable (or each forbidden
pair) before regrouping by total degree. -/
namespace ATG
open Finset Filter Topology MvPolynomial Module
noncomputable section
attribute [local instance] monDegFinite pureDegFinite

variable {s : ℝ}

theorem grade_sigma {σ F : Type} [Finite σ] [Field F] (J : PolyIdeal σ F)
    (A : ℕ → Type) [∀ n, Fintype (A n)] (card : ∀ n, gradeSize J n = Fintype.card (A n))
    (hs : 0 < s) (hs' : s < 1) :
    HasSum (fun p : Σ n, A n => s^p.1) (gradeSeries J s) := by
  let f := fun p : Σ n, A n => s^p.1
  have e (n : ℕ) : ∑' a : A n, f ⟨n,a⟩ = (gradeSize J n : ℝ)*s^n := by
    simp [tsum_fintype,f,card]
  have w := grade_summable J hs hs'
  have h : Summable f := by
    rw [summable_sigma_of_nonneg (fun p => pow_nonneg hs.le p.1)]
    exact ⟨fun _ => (hasSum_fintype _).summable,w.congr (fun n => (e n).symm)⟩
  rw [show gradeSeries J s = ∑' p, f p by
    rw [h.tsum_sigma]; simp_rw [e]; rfl]
  exact h.hasSum

theorem power_product {I A : Type} [Fintype I] (w : A → ℕ) {t u : ℝ}
    (one : HasSum (fun a => s^(w a)) t)
    (all : HasSum (fun f : I → A => s^(∑ i, w (f i))) u) :
    u = t ^ Fintype.card I := by
  classical
  let box := fun b : Finset A => Fintype.piFinset (fun _ : I => b)
  have top : Tendsto box atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b.biUnion fun f => univ.image f)] with c hc
    intro f hf
    exact Fintype.mem_piFinset.mpr fun i => hc
      (mem_biUnion.mpr ⟨f,hf,mem_image_of_mem f (mem_univ i)⟩)
  have all' : Tendsto (fun b : Finset (I → A) => ∑ f ∈ b, s^(∑ i, w (f i)))
      atTop (𝓝 u) := all
  have h := all'.comp top
  have g : Tendsto (fun b : Finset A => ∑ a ∈ b, s^w a) atTop (𝓝 t) := one
  apply tendsto_nhds_unique h
  apply (g.pow (Fintype.card I)).congr'
  filter_upwards with b
  simpa only [prod_const,card_univ,prod_pow_eq_pow_sum] using!
    (prod_univ_sum (fun _ : I => b) (fun _ a => s^(w a)))

variable (I : Type) [Fintype I]

def allPowers : (I → ℕ) ≃ Σ k, MonDeg I k :=
  Finsupp.equivFunOnFinite.symm.trans (Equiv.sigmaFiberEquiv (fun d : I →₀ ℕ => d.degree)).symm

theorem free_grade_series (F : Type) [Field F] (hs : 0 < s) (hs' : s < 1) :
    gradeSeries (⊥ : PolyIdeal I F) s = ((1-s)⁻¹)^Fintype.card I := by
  have card (k : ℕ) : gradeSize (⊥ : PolyIdeal I F) k = Fintype.card (MonDeg I k) := by
    have h := grade_dimension (⊥ : PolyIdeal I F) k
    have e : homogeneousRelations (⊥ : PolyIdeal I F) k = ⊥ := by
      ext; simp [homogeneousRelations]
    rwa [e,finrank_bot,add_zero,full_dimension] at h
  have a := grade_sigma (⊥ : PolyIdeal I F) (MonDeg I) card hs hs'
  apply power_product (I := I) (fun i : ℕ => i) (hasSum_geometric_of_lt_one hs.le hs')
  apply ((allPowers I).hasSum_iff.mpr a).congr_fun
  intro f
  symm
  change s^(Finsupp.equivFunOnFinite.symm f).degree = _
  rw [Finsupp.degree_eq_sum]
  rfl

def exponentU : ℕ ⊕ ℕ → ℕ
  | .inl k => k
  | .inr _ => 0

def exponentV : ℕ ⊕ ℕ → ℕ
  | .inl _ => 0
  | .inr k => k+1

def pairWeight (x : ℕ ⊕ ℕ) := exponentU x + exponentV x

def pairPowers (f : I → ℕ ⊕ ℕ) : (I ⊕ I) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (exponentU ∘ f) (exponentV ∘ f))

theorem pair_pure (f : I → ℕ ⊕ ℕ) : purePower (pairPowers I f) := by
  intro i
  change exponentU (f i) = 0 ∨ exponentV (f i) = 0
  cases f i <;> simp [exponentU,exponentV]

theorem pair_degree (f : I → ℕ ⊕ ℕ) :
    (pairPowers I f).degree = ∑ i, pairWeight (f i) := by
  rw [Finsupp.degree_eq_sum,Fintype.sum_sum_type]
  simp only [pairWeight,sum_add_distrib]
  rfl

def codeOfPair (d : (I ⊕ I) →₀ ℕ) (i : I) : ℕ ⊕ ℕ :=
  match d (.inr i) with
  | 0 => .inl (d (.inl i))
  | k+1 => .inr k

theorem pair_inverse (d : (I ⊕ I) →₀ ℕ) (hd : purePower d) :
    pairPowers I (codeOfPair I d) = d := by
  ext x
  rcases x with i|i
  · change exponentU (codeOfPair I d i) = d (.inl i)
    unfold codeOfPair
    split
    · rfl
    · next e => exact ((hd i).resolve_right (by omega)).symm
  · change exponentV (codeOfPair I d i) = d (.inr i)
    unfold codeOfPair
    split <;> simp_all [exponentV]

def normalPowers : (I → ℕ ⊕ ℕ) ≃ Σ k, PureDeg I k where
  toFun f := ⟨(pairPowers I f).degree,pairPowers I f,rfl,pair_pure I f⟩
  invFun p := codeOfPair I p.2.val
  left_inv f := by
    funext i
    change (match exponentV (f i) with
      | 0 => Sum.inl (exponentU (f i))
      | k+1 => Sum.inr k) = f i
    cases f i <;> rfl
  right_inv p := by
    obtain ⟨k,d,eq,hd⟩ := p
    subst k
    have e := pair_inverse I d hd
    have aux (a : (I ⊕ I) →₀ ℕ) (ha : purePower a) (t : a = d) :
        (⟨a.degree,a,rfl,ha⟩ : Σ k, PureDeg I k) = ⟨d.degree,d,rfl,hd⟩ := by
      subst a; rfl
    exact aux _ (pair_pure I _) e

theorem one_pair_series (hs : 0 < s) (hs' : s < 1) :
    HasSum (fun a => s^(pairWeight a)) ((1+s)/(1-s)) := by
  have t := hasSum_geometric_of_lt_one hs.le hs'
  have e : (1+s)/(1-s) = (1-s)⁻¹ + s*(1-s)⁻¹ := by rw [div_eq_mul_inv,add_mul,one_mul]
  rw [e]
  apply HasSum.sum
  · simpa [Function.comp_def,pairWeight,exponentU,exponentV] using t
  · simpa [Function.comp_def,pairWeight,exponentU,exponentV,pow_succ'] using t.mul_left s

theorem mixed_series (F : Type) [Field F] (hs : 0 < s) (hs' : s < 1) :
    gradeSeries (mixedIdeal I F) s = ((1+s)/(1-s))^Fintype.card I := by
  have h := grade_sigma (mixedIdeal I F) (PureDeg I) (mixed_dimension I F) hs hs'
  apply power_product (I := I) pairWeight (one_pair_series hs hs')
  exact ((normalPowers I).hasSum_iff.mpr h).congr_fun (fun f => congrArg (s^·) (pair_degree I f).symm)

theorem graded_upper [DecidableEq I] {T : I → I → I → ℤ} (ht : ModDiag T)
    (hs : 0 < s) (hs' : s < 1) :
    gradeSeries (outIdeal T) s ≤ ((1+s)/(1-s))^Fintype.card I := by
  rw [← mixed_series I (ZMod 2) hs hs']
  exact (grade_summable _ hs hs').tsum_le_tsum
    (fun k => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (output_grade_le ht k)) (by positivity))
    (grade_summable _ hs hs')
