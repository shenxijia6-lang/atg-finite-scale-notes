import FiniteSupplement.Saturation

/-! Supplement, lines 71–77. The strict coefficient uses the prescribed
weak upper bound on δ, including its endpoint. -/
namespace ATG.FiniteSupplement
open Finset
noncomputable section
variable {s m N K x y z : ℕ} {a h : ℝ}

theorem near_gap (p : Cap K x y z) (hd : 0 < delta a h) :
    let u := gap K x z
    let v := gap K y z
    let d := cost3 a h x y z - (side a h + side (1-a) h)*B K
    d = side a h*u + side (1-a) h*v - 2*delta a h*B z ∧
      (mu a - 12*K*delta a h)*(u+v) ≤ d := by
  dsimp only
  have e : cost3 a h x y z - (side a h + side (1-a) h)*B K =
      side a h*gap K x z + side (1-a) h*gap K y z - 2*delta a h*B z := by
    rw [cost_identity a h K]
    unfold delta
    ring
  refine ⟨e,?_⟩
  rw [e]
  linarith [p.weighted_gap (a := a) h, mul_le_mul_of_nonneg_left p.bridge hd.le]

theorem near_positive (hk : 0 < K) (ha : 0 < a) (hb : a < 1)
    (small : delta a h ≤ mu a/(20*K)) : 0 < mu a - 12*K*delta a h := by
  have pos : 0 < mu a := lt_min ha (sub_pos.mpr hb)
  have t := (le_div_iff₀ (by positivity : 0 < (20:ℝ)*K)).mp small
  linarith

/-- Only terms with g ≥ K enter the one-middle-point estimate. -/
theorem near_width (hk : 0 < K) (ha : 0 < a) (hb : a < 1)
    (hd : 0 < delta a h) (small : delta a h ≤ mu a/(20*K))
    (p : 0 < x ∧ 0 < y ∧ 0 < z)
    (c : cost3 a h x y z ≤ (side a h + side (1-a) h)*B K)
    (large : K ≤ capacity x y z) :
    gap K x z = 0 ∧ gap K y z = 0 ∧ z = 1 ∧ x = K ∧ y = K ∧ capacity x y z = K := by
  have cap := capacity_test_all hk p large
  have gp := cap.gaps
  have zero : gap K x z + gap K y z ≤ 0 := by
    by_contra! t
    exact (not_lt_of_ge ((near_gap cap hd).2.trans (sub_nonpos.mpr c)))
      (mul_pos (near_positive hk ha hb small) t)
  have u : gap K x z = 0 := by linarith [gp.1,gp.2.1]
  have v : gap K y z = 0 := by linarith [gp.1,gp.2.1]
  have z0 : B z ≤ 0 := by simpa only [u,v,add_zero,mul_zero] using cap.bridge
  have ez : z = 1 := B_inj p.2.2 one_pos (by rw [B_one]; exact le_antisymm z0 (B_nn p.2.2))
  have ex : x = K := B_inj p.1 hk (by simpa [gap, ez, sub_eq_zero] using u)
  have ey : y = K := B_inj p.2.1 hk (by simpa [gap, ez, sub_eq_zero] using v)
  exact ⟨u,v,ez,ex,ey,le_antisymm ((capacity_pair x y z).trans (by simp [ez,ex,ey])) large⟩

theorem near_rigidity (_hm : 0 < m) (hk : 0 < K) (hn : N = m*K)
    (ha : 0 < a) (hb : a < 1)
    (hd : 0 < delta a h) (small : delta a h ≤ mu a/(20*K))
    (hs : s ≤ m) (T : Fin s → Term N) (eq : (∑ i, (T i).maps.output) = shared3 N)
    (cost : ∀ i, (T i).cost a h ≤ (side a h + side (1-a) h)*B K) :
    s = m ∧ (∀ i, capacity (T i).x (T i).y (T i).z = K) ∧
      (∀ i, (T i).x = K ∧ (T i).y = K ∧ (T i).z = 1) ∧
      ∃! I, Realizes K T I := by
  have step (i) := near_width hk ha hb hd small (T i).pos (cost i)
  have le (i) : capacity (T i).x (T i).y (T i).z ≤ K := by
    rcases le_total (capacity (T i).x (T i).y (T i).z) K with u|u
    · exact u
    · exact (step i u).2.2.2.2.2.le
  obtain ⟨es,full⟩ := capacity_full hk hn hs T (exact_capacity T eq) le
  have width (i) : (T i).x = K ∧ (T i).y = K ∧ (T i).z = 1 := by
    obtain ⟨_,_,z0,x0,y0,_⟩ := step i (full i).ge
    exact ⟨x0,y0,z0⟩
  exact ⟨es,full,width,partition_after_widths hk (by rwa [es]) T eq width⟩

theorem near_converse (hm : 0 < m) (hk : 0 < K) (hn : N = m*K)
    (ha : 0 < a) (hb : a < 1)
    (_hd : 0 < delta a h) (_small : delta a h ≤ mu a/(20*K))
    (I : Fin m → Finset (Fin N)) (b : Blocks K I) :
    let C := (side a h + side (1-a) h)*B K
    ∃ T : Fin m → Term N, (∑ i, (T i).maps.output) = shared3 N ∧ Realizes K T I ∧
      (∀ i, (T i).x = K ∧ (T i).y = K ∧ (T i).z = 1 ∧ (T i).cost a h = C) ∧
      IsGreatest (Set.range fun i => (T i).cost a h) C := by
  obtain ⟨T,e,r,u,_⟩ := collinear_converse hm hk hn ha hb I b
  intro C
  have c (i) : (T i).cost a h = C := by
    rw [Term.cost,(u i).1,(u i).2.1,(u i).2.2.1]
    exact (tree_tensor K a h).2.1
  refine ⟨T,e,r,fun i => ⟨(u i).1,(u i).2.1,(u i).2.2.1,c i⟩,
    ⟨⟨⟨0,hm⟩,c _⟩,?_⟩⟩
  rintro _ ⟨i,rfl⟩
  exact (c i).le

end
end ATG.FiniteSupplement
