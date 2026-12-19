import ATG.ProductTerms
import ATG.Lower

/-! Manuscript (L) directly from the product form of 8.1, including
the minimum over centers. No special three-point comparison is needed. -/
namespace ATG
open Real Finset
open scoped Classical
noncomputable section

variable {b q m d N : ℕ} {a h ε C x y p : ℝ} {noG : Bool}

theorem siteFrob {S : Type} [Fintype S] {I : S → Type} [∀ s, Fintype (I s)]
    (cells : Fintype (Cells I)) (X : SiteTensor I) :
    @frob _ _ _ _ cells (siteCoeff I).toLinearMap X = siteNorm X := by
  unfold frob siteNorm
  simp only [LinearEquiv.coe_coe]
  congr 3
  exact Subsingleton.elim _ _

theorem product_error_of_admissible {S : Type} [Fintype S] {Y : LabelFamily S}
    {n : ℕ} (Z : SiteTensor (Y.localPower n)) (inst : ∀ s, Fintype (Y.localPower n s))
    (cells : Fintype (Cells (Y.localPower n)))
    (adm : @Admissible _ _ _ _ cells (@siteCoeff S _ _ inst).toLinearMap (Y.power n) Z b q ε noG) :
    ∃ A : ProductError Y n b q, A.Z = Z ∧ A.rel ≤ ε := by
  have e : inst = (inferInstance : ∀ s, Fintype (Y.localPower n s)) := Subsingleton.elim _ _
  rw [e] at adm
  obtain ⟨G,L,eq,u,g,_,l⟩ := adm
  rw [siteFrob,siteFrob] at l
  refine ⟨⟨Z,G,L,eq,u,g⟩,rfl,(div_le_iff₀ (Y.power_norm_pos n)).mpr ?_⟩
  exact (siteNorm_instances _ _ L).le.trans
    (l.trans_eq (congrArg (ε * ·) (siteNorm_instances _ _ (Y.power n))))

theorem sitePrice_instances {S : Type} [Fintype S] {P : S ↪ Plane}
    (F : SiteSpectrum P) {I : S → Type} (i j : ∀ s, Fintype (I s)) (X : SiteTensor I) :
    @sitePrice S _ _ I i F X = @sitePrice S _ _ I j F X := by
  rw [Subsingleton.elim i j]

def productReading {S : Type} [Fintype S] {P : S ↪ Plane}
    (F : SiteSpectrum P) (Y : LabelFamily S) (n : ℕ) (X : SiteTensor (Y.localPower n)) :=
  sitePrice F X

theorem productReading_eq {S : Type} [Fintype S] {P : S ↪ Plane}
    (F : SiteSpectrum P) (Y : LabelFamily S) (n : ℕ)
    (X : SiteTensor (Y.localPower n)) (i : ∀ s, Fintype (Y.localPower n s)) :
    productReading F Y n X = @sitePrice S _ _ _ i F X := sitePrice_instances F _ _ _

theorem cost_from_comparison (ha : 0 < a) (hb : a < 1) (hn : 1 ≤ N)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (small : x ≤ alpha ε) (ht : 0 < theta (alpha ε) y)
    (lower : theta x y * (Delta a h * B N - p) ≤
      (x+y)*(delta a h * B N) + Delta a h * entropy x y)
    (upper : p ≤ C + Delta a h * B m) :
    Delta a h * (B N-B m) - loss a h N (alpha ε) y ≤ C := by
  have t : 0 < theta x y := by unfold theta at *; linarith
  have v : Delta a h * B N - p ≤ loss a h N (alpha ε) y :=
    ((le_div_iff₀' t).mpr lower).trans
      (loss_ratio_mono hx hy small ht (mul_nonneg (coefficients ha hb h).1 (B_nn hn))
        (delta_positive a h).le)
  linarith

variable (ha : 0 < a) (hb : a < 1) (hd : 1 ≤ d) (n : ℕ)
    (F : SiteSpectrum (trianglePlacement ha hb h))

theorem product_center_bound (A : ProductError (triangleLabel hd) n b q)
    (external : Comparison81Product F A) (hq : 1 ≤ q)
    (ht : 0 < theta (alpha A.rel) (beta b q)) :
    let x := alpha A.rel
    let y := beta b q
    theta x y * (Delta a h * B (d^n) - productReading F (triangleLabel hd) n A.Z) ≤
      (x+y)*(delta a h * B (d^n)) + Delta a h * entropy x y := by
  obtain ⟨lo,χ,minimal,l,g⟩ := external hq (A.nonzero hq (A.rel_small ht)) ht
  have bound := minimal.2 (Set.mem_range_self (a,h))
  rw [triangle_center_power] at bound
  rw [triangle_target_power,triangle_semi_placed] at lo
  dsimp only
  rw [add_mul]
  refine le_trans lo (add_le_add (add_le_add ?_ ?_) le_rfl)
  · exact mul_le_mul_of_nonneg_left (l.trans bound) (alpha_nonneg A.rel_nonneg)
  · exact mul_le_mul_of_nonneg_left (g.trans bound) (beta_nonneg _ _)

theorem F3_product_lower (hm : 1 ≤ m) (hq : 1 ≤ q) (he : 0 ≤ ε) (hs : ε < 1)
    (noG : Bool) (ht : 0 < theta (alpha ε) (beta b q))
    (external : ∀ A : ProductError (triangleLabel hd) n b q, Comparison81Product F A) :
    Delta a h*(B (d^n)-B m) - loss a h (d^n) (alpha ε) (beta b q) ≤
      F3 a noG (d^n) m b q ε h := by
  have hn : 1 ≤ d^n := Nat.one_le_pow _ _ hd
  obtain ⟨k,hk,t,adm,top⟩ := (F3_min (b := b) (q := q) (noG := noG) ha hb hn hm he hs h).1
  have mem := (wordOutput_admissible hd n t).mpr adm
  obtain ⟨A,eq,small⟩ := product_error_of_admissible (Y := triangleLabel hd) (n := n)
    (wordOutput hd n t) _ _ mem
  have v := alpha_mono A.rel_nonneg small
  have pos : 0 < theta (alpha A.rel) (beta b q) := by unfold theta at *; linarith
  have lo := product_center_bound ha hb hd n F A (external A) hq pos
  apply cost_from_comparison ha hb hn (alpha_nonneg A.rel_nonneg) (beta_nonneg _ _) v ht lo
  rw [eq]
  exact (productReading_eq F _ _ _ _).le.trans (wordOutput_price hd n t ha hb F hk top)

