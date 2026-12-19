import ATG.UniformDomain
import ATG.SharpScale

/-! (1) and (2) with unbundled arrays. Only eventual admissibility is
needed. Convergence of the error budget supplies its strict upper bound. -/
namespace ATG
open Real Filter Topology
noncomputable section

def onBudget (m b q : ℕ) (ε : ℝ) : Budget :=
  if h : 1 ≤ m ∧ 1 ≤ q ∧ 0 ≤ ε ∧ ε < 1 then
    ⟨m,b,q,ε,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
  else ⟨1,0,1,0,le_rfl,le_rfl,le_rfl,zero_lt_one⟩

theorem onBudget_eq {m b q : ℕ} {ε : ℝ}
    (h : 1 ≤ m ∧ 1 ≤ q ∧ 0 ≤ ε ∧ ε < 1) :
    let p := onBudget m b q ε
    p.m = m ∧ p.b = b ∧ p.q = q ∧ p.ε = ε := by
  simp [onBudget,h]

theorem UniformlyZero.congr {X : Type} {u v : ℕ → X → ℝ} (h : UniformlyZero u)
    (e : ∀ᶠ n in atTop, ∀ x, u n x = v n x) : UniformlyZero v := by
  intro η hη
  filter_upwards [h η hη,e] with n hn eq
  intro x; rw [← eq]; exact hn x

variable {d : ℕ} {H a : ℝ}

theorem uniform_arrays_of_lower (hd : 2 ≤ d) (noG : Bool)
    (m b q : ℕ → Strip H → ℕ) (ε : ℕ → Strip H → ℝ)
    (valid : ∀ᶠ n in atTop, ∀ x, 1 ≤ m n x ∧ 1 ≤ q n x ∧ 0 ≤ ε n x)
    (he : UniformlyZero ε)
    (hy : UniformlyZero (fun n x => (b n x:ℝ) / q n x))
    (hm : UniformlyZero (fun n x => B (m n x)/n))
    (external : ∀ᶠ n in atTop, ∀ x : Strip H,
      ∀ p : Budget, p.b = b n x → p.q = q n x → p.lowerAt x.a x.h (d^n) noG) :
    let err := fun n (x : Strip H) =>
      F3 x.a noG (d^n) (m n x) (b n x) (q n x) (ε n x) x.h/n - Delta x.a x.h*B d
    UniformlyZero err ∧
    (∀ᶠ n in atTop, BddAbove (Set.range (fun x => |err n x|))) ∧
    Tendsto (supAbs err) atTop (𝓝 0) := by
  intro err
  let p := fun n x => onBudget (m n x) (b n x) (q n x) (ε n x)
  have eq : ∀ᶠ n in atTop, ∀ x, (p n x).m = m n x ∧ (p n x).b = b n x ∧
      (p n x).q = q n x ∧ (p n x).ε = ε n x := by
    filter_upwards [valid,he 1 zero_lt_one] with n h s
    intro x
    exact onBudget_eq ⟨(h x).1,(h x).2.1,(h x).2.2,lt_of_le_of_lt (le_abs_self _) (s x)⟩
  have ex : ∀ᶠ n in atTop, ∀ x : Strip H, (p n x).lowerAt x.a x.h (d^n) noG := by
    filter_upwards [eq,external] with n hn en
    exact fun x => en x (p n x) (hn x).2.1 (hn x).2.2.1
  have t := uniform_positions_of_lower hd p noG
    (he.congr (eq.mono fun _ g x => (g x).2.2.2.symm))
    (hy.congr (eq.mono (fun _ g x => by rw [Budget.ratio,(g x).2.1,(g x).2.2.1])))
    (hm.congr (eq.mono (fun _ g x => by rw [(g x).1]))) ex
  have E : ∀ᶠ n in atTop, ∀ x, positionError d p noG n x = err n x := by
    filter_upwards [eq] with n g
    intro x
    rw [positionError,Budget.cost,(g x).1,(g x).2.1,(g x).2.2.1,(g x).2.2.2]
  have lim := t.1.congr E
  refine ⟨lim,?_,lim.sup_tendsto⟩
  filter_upwards [E] with n f
  simp_rw [← f]
  exact t.2.1 n

theorem scale_arrays_of_lower (ha : 0 < a) (hb : a < 1) (hd : 2 ≤ d)
    (h : ℕ → ℝ) (hg : Tendsto h atTop (𝓝 0)) (noG : Bool)
    (m b q : ℕ → ℕ) (ε : ℕ → ℝ)
    (valid : ∀ᶠ n in atTop, 1 ≤ m n ∧ 1 ≤ q n ∧ 0 ≤ ε n)
    (he : Tendsto ε atTop (𝓝 0))
    (hy : Tendsto (fun n => (b n:ℝ) / q n) atTop (𝓝 0))
    (hm : Tendsto (fun n => B (m n)/(delta a (h n)*B (d^n))) atTop (𝓝 0))
    (grow : Tendsto (fun n => delta a (h n)*√(B (d^n))) atTop atTop)
    (external : ∀ᶠ n in atTop, ∀ u : Budget,
      u.b = b n → u.q = q n → u.lowerAt a (h n) (d^n) noG) :
    Tendsto (fun n => (F3 a noG (d^n) (m n) (b n) (q n) (ε n) (h n) - B (d^n)) /
      (delta a (h n)*B (d^n))) atTop (𝓝 1) := by
  let p := fun n => onBudget (m n) (b n) (q n) (ε n)
  have eq : ∀ᶠ n in atTop, (p n).m = m n ∧ (p n).b = b n ∧ (p n).q = q n ∧ (p n).ε = ε n := by
    filter_upwards [valid,he.eventually (gt_mem_nhds zero_lt_one)] with n g e
    exact onBudget_eq ⟨g.1,g.2.1,g.2.2,e⟩
  have ex : ∀ᶠ n in atTop, (p n).lowerAt a (h n) (d^n) noG := by
    filter_upwards [eq,external] with n hn en
    exact en (p n) hn.2.1 hn.2.2.1
  apply (scale_positions_of_lower ha hb hd hg p noG
    (he.congr' (eq.mono fun _ g => g.2.2.2.symm))
    (hy.congr' (eq.mono fun _ g => by simp only [Budget.ratio,g.2.1,g.2.2.1]))
    (hm.congr' (eq.mono fun _ g => by simp only [g.1])) grow ex).congr'
  filter_upwards [eq] with n g
  rw [Budget.cost,g.1,g.2.1,g.2.2.1,g.2.2.2]

theorem uniform_budget_arrays (hd : 2 ≤ d) (noG : Bool)
    (m b q : ℕ → Strip H → ℕ) (ε : ℕ → Strip H → ℝ)
    (valid : ∀ᶠ n in atTop, ∀ x, 1 ≤ m n x ∧ 1 ≤ q n x ∧ 0 ≤ ε n x)
    (he : UniformlyZero ε)
    (hy : UniformlyZero (fun n x => (b n x:ℝ) / q n x))
    (hm : UniformlyZero (fun n x => B (m n x)/n))
    (external : ∀ᶠ n in atTop, ∀ x : Strip H,
      ∃ P : PlaneSpectrum x.a x.h, Comparison81 P (d^n)) :
    let err := fun n (x : Strip H) =>
      F3 x.a noG (d^n) (m n x) (b n x) (q n x) (ε n x) x.h/n - Delta x.a x.h*B d
    UniformlyZero err ∧
    (∀ᶠ n in atTop, BddAbove (Set.range (fun x => |err n x|))) ∧
    Tendsto (supAbs err) atTop (𝓝 0) := by
  apply uniform_arrays_of_lower hd noG m b q ε valid he hy hm
  filter_upwards [external] with n en
  intro x p _ _
  obtain ⟨P,ext⟩ := en x
  exact p.lower_three (Nat.one_le_pow _ _ (by omega)) x.left x.right P ext noG

theorem scale_budget_arrays (ha : 0 < a) (hb : a < 1) (hd : 2 ≤ d)
    (h : ℕ → ℝ) (hg : Tendsto h atTop (𝓝 0)) (noG : Bool)
    (m b q : ℕ → ℕ) (ε : ℕ → ℝ)
    (valid : ∀ᶠ n in atTop, 1 ≤ m n ∧ 1 ≤ q n ∧ 0 ≤ ε n)
    (he : Tendsto ε atTop (𝓝 0))
    (hy : Tendsto (fun n => (b n:ℝ) / q n) atTop (𝓝 0))
    (hm : Tendsto (fun n => B (m n)/(delta a (h n)*B (d^n))) atTop (𝓝 0))
    (grow : Tendsto (fun n => delta a (h n)*√(B (d^n))) atTop atTop)
    (external : ∀ᶠ n in atTop, ∃ P : PlaneSpectrum a (h n), Comparison81 P (d^n)) :
    Tendsto (fun n => (F3 a noG (d^n) (m n) (b n) (q n) (ε n) (h n) - B (d^n)) /
      (delta a (h n)*B (d^n))) atTop (𝓝 1) := by
  apply scale_arrays_of_lower ha hb hd h hg noG m b q ε valid he hy hm grow
  filter_upwards [external] with n en
  intro p _ _
  obtain ⟨P,ext⟩ := en
  exact p.lower_three (Nat.one_le_pow _ _ (by omega)) ha hb P ext noG
