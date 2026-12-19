import ATG.Truncate
namespace ATG
open Finset
noncomputable section

variable {N Q R a b c p q r : ℕ} {ε d e f i j k s M v u : ℝ} {noG : Bool}

def routeTree (R N : ℕ) : Quad (Fin N) R R R 1 1 1 where
  one A l _ _ := if h : A.val < R then endpoint ⟨A.val,h⟩ l else 0
  two B l m _ := if h : B.val < R then middle ⟨B.val,h⟩ l m else 0
  three C _ m n := if h : C.val < R then middle ⟨C.val,h⟩ m n else 0
  four D _ _ n := if h : D.val < R then endpoint ⟨D.val,h⟩ n else 0

theorem route_eval (R N : ℕ) (A B C D : Fin N) :
    (routeTree R N).array (A,B,C,D) =
      if A.val < R ∧ A = B ∧ B = C ∧ C = D then 1 else 0 := by
  by_cases hA : A.val < R
  · by_cases hB : B.val < R
    · by_cases hC : C.val < R
      · by_cases hD : D.val < R
        · simpa [routeTree,Quad.array,Quad.value,hA,hB,hC,hD,Fin.ext_iff] using
            (tree4 (R := R) ⟨A.val,hA⟩ ⟨B.val,hB⟩ ⟨C.val,hC⟩ ⟨D.val,hD⟩)
        · have h : C ≠ D := by rintro rfl; contradiction
          simp [routeTree,Quad.array,Quad.value,hD,h]
      · have h : B ≠ C := by rintro rfl; contradiction
        simp [routeTree,Quad.array,Quad.value,hC,h]
    · have h : A ≠ B := by rintro rfl; contradiction
      simp [routeTree,Quad.array,Quad.value,hB,h]
  · simp [routeTree,Quad.array,Quad.value,hA]

def quadSet (d e f i j k : ℝ) (noG : Bool) (N Q : ℕ) (ε : ℝ) : Set ℝ :=
  {C | ∃ a b c p q r : ℕ, ∃ t : Quad (Fin N) a b c p q r,
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < p ∧ 0 < q ∧ 0 < r ∧
    Meets N 0 Q ε noG (diagonal4 N) t.array ∧ cost4 d e f i j k a b c p q r = C}

theorem quad_witness (hn : 1 ≤ N) (hQ : 1 ≤ Q) (he : 0 ≤ ε) (hs : ε < 1)
    {C : ℝ} (h : C ∈ quadSet d e f i j k noG N Q ε) :
    ∃ a b c p q r, Four (retain N 0 ε) a b c p q r ∧ cost4 d e f i j k a b c p q r ≤ C := by
  obtain ⟨a,b,c,p,q,r,t,ha,hb,hc,hp,hq,hr,hg,hcst⟩ := h
  exact ⟨a,b,c,p,q,r,projected_four t ha hb hc hp hq hr hQ (omitted he hs hn).1 hg,hcst.le⟩

theorem quad_upper (hn : 1 ≤ N) (he : 0 ≤ ε) (hs : ε < 1) :
    (d+e+f)*B (retain N 0 ε) ∈ quadSet d e f i j k noG N Q ε := by
  have h := (omitted he hs hn).1
  refine ⟨_,_,_,_,_,_,routeTree (retain N 0 ε) N,h,h,h,Nat.one_pos,Nat.one_pos,Nat.one_pos,
    truncated_four he hs hn (route_eval _ _),?_⟩
  unfold cost4
  rw [B_one]
  ring

theorem quad_least (hn : 1 ≤ N) (hQ : 1 ≤ Q) (he : 0 ≤ ε) (hs : ε < 1)
    (ds : s ≤ d) (es : s ≤ e) (fs : s ≤ f)
    (hi : d+e-i ≤ M) (hj : e+f-j ≤ M) (hk : d+e+f-k ≤ M)
    (hm : 0 ≤ M) (small : M < s/(12*(retain N 0 ε : ℝ))) (noG : Bool) :
    IsLeast (quadSet d e f i j k noG N Q ε) ((d+e+f)*B (retain N 0 ε)) := by
  have rp : 0 < retain N 0 ε := (omitted he hs hn).1
  exact fourPrices _ ds es fs hi hj hk hm
    (fun _ _ _ n l e₀ e₁ _ c => quad_witness n l e₀ e₁ c)
    (fun _ _ _ n _ e₀ e₁ => quad_upper n e₀ e₁) hn hQ he hs
    ((lt_div_iff₀' (by positivity)).mp small)

theorem quad_unique (hn : 1 ≤ N) (hQ : 1 ≤ Q) (he : 0 ≤ ε) (hs : ε < 1)
    (ds : s ≤ d) (es : s ≤ e) (fs : s ≤ f)
    (hi : d+e-i ≤ M) (hj : e+f-j ≤ M) (hk : d+e+f-k ≤ M)
    (hm : 0 ≤ M) (small : M < s/(12*(retain N 0 ε : ℝ)))
    (t : Quad (Fin N) a b c p q r)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hg : Meets N 0 Q ε noG (diagonal4 N) t.array)
    (hmin : IsLeast (quadSet d e f i j k noG N Q ε) (cost4 d e f i j k a b c p q r)) :
    a = retain N 0 ε ∧ b = retain N 0 ε ∧ c = retain N 0 ε ∧ p = 1 ∧ q = 1 ∧ r = 1 := by
  have rp : 0 < retain N 0 ε := (omitted he hs hn).1
  have w := projected_four t ha hb hc hp hq hr hQ rp hg
  exact (fourExclusion w ds es fs hi hj hk hm ((lt_div_iff₀' (by positivity)).mp small)).2
    (hmin.2 (quad_upper hn he hs))

def movingSet (N Q : ℕ) (ε : ℝ) (noG : Bool) (v u : ℝ) :=
  quadSet (side 1 u) (side 1 (v-u)) (side 1 v) (side 2 v) (side 2 u) 3 noG N Q ε

def movingMin (N Q : ℕ) (ε : ℝ) (noG : Bool) (v u : ℝ) :=
  sInf (movingSet N Q ε noG v u)

theorem moving_least (hn : 1 ≤ N) (hQ : 1 ≤ Q) (he : 0 ≤ ε) (hs : ε < 1)
    (hv : 0 < v) (vs : v ≤ 1/(6*Real.sqrt (retain N 0 ε)))
    (hu : |u| ≤ v/2) (noG : Bool) :
    IsLeast (movingSet N Q ε noG v u) (path v u * B (retain N 0 ε)) := by
  refine ⟨quad_upper hn he hs, fun C hc => ?_⟩
  rcases le_total C (path v u * B (retain N 0 ε)) with t|t
  · have w : Route (retain N 0 ε) v u C := ⟨quad_witness hn hQ he hs hc,t⟩
    exact (w.eq hv vs hu).ge
  · exact t

theorem moving_deriv (hn : 1 ≤ N) (hQ : 1 ≤ Q) (he : 0 ≤ ε) (hs : ε < 1)
    (hr : 2 ≤ retain N 0 ε) (hv : 0 < v) (vs : v ≤ 1/(6*Real.sqrt (retain N 0 ε)))
    (noG : Bool) :
    HasDerivAt (movingMin N Q ε noG v) (-v / side 1 v * B (retain N 0 ε)) 0 ∧
      -v / side 1 v * B (retain N 0 ε) < 0 := by
  apply crossing hr hv vs
  intro u hu
  have w := moving_least hn hQ he hs hv vs hu noG
  unfold movingMin
  rw [w.csInf_eq]
  exact ⟨quad_witness hn hQ he hs w.1,le_rfl⟩
