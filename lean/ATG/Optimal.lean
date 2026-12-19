import ATG.TriangleModel

namespace ATG
open Finset Real
noncomputable section

def triMin (a : ℝ) (noG : Bool) (N m b q : ℕ) (ε h : ℝ) :=
  sInf (triSet a noG N m b q ε h)

variable {N m b q : ℕ} {a ε : ℝ} {noG : Bool}

theorem width_bound {l : ℝ} (hl : 0 < l) (U : ℝ) :
    ∃ T : ℕ, ∀ n : ℕ, 0 < n → l*B n ≤ U → n < T := by
  obtain ⟨T,hT⟩ := exists_nat_gt (exp (U/l * log 2))
  refine ⟨T,fun n hn h => ?_⟩
  have r := (le_div_iff₀' hl).mpr h
  have s := (div_le_iff₀ ln2pos).mp r
  exact Nat.cast_lt (α := ℝ) |>.mp
    (((log_le_iff_le_exp (by positivity : (0:ℝ) < n)).mp s).trans_lt hT)

theorem finite_widths (ha : 0 < a) (hb : a < 1) (h U : ℝ) :
    ∃ S : Finset (ℕ × ℕ × ℕ), ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z →
      cost3 a h x y z ≤ U → (x,y,z) ∈ S := by
  classical
  have l := ha.trans_le (side_ge a h)
  have r := (sub_pos.mpr hb).trans_le (side_ge (1-a) h)
  obtain ⟨X,ex⟩ := width_bound l U
  obtain ⟨Y,ey⟩ := width_bound r U
  obtain ⟨Z,ez⟩ := width_bound (show (0:ℝ) < 1 by norm_num) U
  refine ⟨range X ×ˢ range Y ×ˢ range Z, ?_⟩
  intro x y z hx hy hz hc
  have f := mul_nonneg l.le (B_nn hx)
  have g := mul_nonneg r.le (B_nn hy)
  have k := B_nn hz
  unfold cost3 at hc
  exact mem_product.mpr ⟨mem_range.mpr (ex _ hx (by linarith)), mem_product.mpr
    ⟨mem_range.mpr (ey _ hy (by linarith)),mem_range.mpr (ez _ hz (by linarith))⟩⟩

theorem finite_arrays (ha : 0 < a) (hb : a < 1) (m : ℕ) (h U : ℝ) :
    ∃ S : Finset (Σ k : ℕ, Fin k → ℕ × ℕ × ℕ), ∀ k ≤ m, ∀ x y z : Fin k → ℕ,
      (∀ i, 0 < x i ∧ 0 < y i ∧ 0 < z i ∧ cost3 a h (x i) (y i) (z i) ≤ U) →
      (⟨k,fun i => (x i,y i,z i)⟩ : Σ k : ℕ, Fin k → ℕ × ℕ × ℕ) ∈ S := by
  obtain ⟨T,ht⟩ := finite_widths ha hb h U
  refine ⟨(range (m+1)).sigma (fun k => Fintype.piFinset (fun _ : Fin k => T)),?_⟩
  intro k hk x y z hxyz
  refine mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hk),Fintype.mem_piFinset.mpr ?_⟩
  intro i
  obtain ⟨u,v,w,f⟩ := hxyz i
  exact ht _ _ _ u v w f

theorem finite_costs (ha : 0 < a) (hb : a < 1) (h U : ℝ) :
    ∃ S : Finset ℝ, ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z →
      cost3 a h x y z ≤ U → cost3 a h x y z ∈ S := by
  classical
  obtain ⟨S,hS⟩ := finite_widths ha hb h U
  exact ⟨S.image (fun p => cost3 a h p.1 p.2.1 p.2.2),
    fun x y z hx hy hz hc => mem_image.mpr ⟨(x,y,z),hS x y z hx hy hz hc,rfl⟩⟩

theorem tri_attained (ha : 0 < a) (hb : a < 1) (hn : 0 < N) (hm : 0 < m)
    (he : 0 ≤ ε) (hs : ε < 1) (h : ℝ) :
    IsLeast (triSet a noG N m b q ε h) (triMin a noG N m b q ε h) := by
  classical
  let D := triSet a noG N m b q ε h
  let U := (1+2*delta a h)*B (block (retain N 0 ε) m)
  have upper : U ∈ D := tree_price hn hm he hs
  obtain ⟨S,cover⟩ := finite_costs ha hb h U
  let A := S.filter (· ∈ D)
  haveI : NeZero m := ⟨hm.ne'⟩
  have smaller (C : ℝ) (hf : C ∈ D) (hC : C ≤ U) : ∃ d ∈ A, d ≤ C := by
    obtain ⟨x,y,z,t,hp,hg,hc⟩ := hf
    obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => cost3 a h (x j) (y j) (z j)) univ_nonempty
    obtain ⟨px,py,pz⟩ := hp i
    exact ⟨_,mem_filter.mpr ⟨cover _ _ _ px py pz ((hc i).trans hC),
      x,y,z,t,hp,hg,fun j => hi j (mem_univ _)⟩,hc i⟩
  obtain ⟨u,hu,hu'⟩ := smaller U upper le_rfl
  obtain ⟨d,hd,hl⟩ := exists_min_image A id ⟨u,hu⟩
  have least : IsLeast D d := by
    refine ⟨(mem_filter.mp hd).2,fun C hC => ?_⟩
    rcases le_total C U with p|p
    · obtain ⟨e,hf,he'⟩ := smaller C hC p
      exact (hl e hf).trans he'
    · exact (hl u hu).trans (hu'.trans p)
  change IsLeast D (sInf D)
  rw [least.csInf_eq]
  exact least

theorem triangle_finite (ha : 0 < a) (hb : a < 1)
    (hn : 1 ≤ N) (hm : 1 ≤ m) (hq : 1 ≤ q) (he : 0 ≤ ε) (hs : ε < 1)
    (hr : 1 ≤ retain N b ε) (h : ℝ) (noG : Bool) :
    let K := block (retain N b ε) m
    let F := triMin a noG N m b q ε h
    (1+delta a h)*B K ≤ F ∧
    (0 < delta a h → delta a h ≤ mu a/20 →
      (1+delta a h)*B K + delta a h*min (B K) (bits (mu a/(20*delta a h))) ≤ F) ∧
    (K = block (retain N 0 ε) m → delta a h ≤ mu a/(20*K) →
      F = (1+2*delta a h)*B K) :=
  finitePrices _ ha hb (fun _ _ _ _ _ _ p s t e f _ => tri_reduction p s t e f)
    hn hm hq he hs hr (tri_attained ha hb hn hm he hs h)

theorem blocks_equal (N m : ℕ) (h : b = 0 ∨ ε = 0) :
    block (retain N b ε) m = block (retain N 0 ε) m := by
  rcases h with rfl|rfl <;> simp [retain]

theorem triangle_height (ha : 0 < a) (hb : a < 1)
    (hn : 1 ≤ N) (hm : 1 ≤ m) (hq : 1 ≤ q) (he : 0 ≤ ε) (hs : ε < 1)
    (hr : 1 ≤ retain N b ε) (h : ℝ) (noG : Bool)
    (eq : block (retain N b ε) m = block (retain N 0 ε) m)
    (small : h^2 ≤ a*(1-a)*mu a/(5*block (retain N b ε) m)) :
    triMin a noG N m b q ε h = (1+2*delta a h)*B (block (retain N b ε) m) := by
  apply (triangle_finite ha hb hn hm hq he hs hr h noG).2.2 eq
  have hb' := sub_pos.mpr hb
  have hk := (block_cover hr hm).1
  apply (delta_upper ha hb h).trans
  rw [div_le_iff₀ (by positivity : 0 < 4*a*(1-a))]
  apply small.trans_eq
  field_simp
  ring
