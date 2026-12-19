import ATG.WireQuad

/-! Equality of the complete price sets. No membership in a particular
tag order or a preliminary list of parallel families is assumed. -/
namespace ATG
open Finset
open scoped Classical
noncomputable section

variable {s N m b q : ℕ} {a h ε : ℝ} {noG : Bool}

abbrev CommonFormat (s N : ℕ) := SiteTensor (fun _ : Fin s => Fin N)

def WireAdmissible (Z : CommonFormat s N) (b q : ℕ) (ε : ℝ) (noG : Bool) :=
  Admissible (siteCoeff _).toLinearMap (commonDiagonal (Fin s) N) Z b q ε noG

def wireMaximum (P : Fin s ↪ Plane) (noG : Bool) (N m b q : ℕ) (ε : ℝ) : Set ℝ :=
  {C | ∃ k, k ≤ m ∧ ∃ t : Fin k → CommonWire s N,
    WireAdmissible (∑ i, (t i).output) b q ε noG ∧
    IsGreatest (Set.range (fun i => (t i).cost P)) C}

def wireSingle (P : Fin s ↪ Plane) (noG : Bool) (N b q : ℕ) (ε : ℝ) : Set ℝ :=
  {C | ∃ t : CommonWire s N, WireAdmissible t.output b q ε noG ∧ t.cost P = C}

theorem common_diagonal_three (N : ℕ) :
    asTriple N (commonDiagonal (Fin 3) N) = shared3 N := by
  rw [commonDiagonal,map_sum,shared3]
  exact sum_congr rfl fun _ _ => asTriple_basis _

theorem common_diagonal_four (N : ℕ) :
    asQuad N (commonDiagonal (Fin 4) N) = shared4 N := by
  rw [commonDiagonal,map_sum,shared4]
  exact sum_congr rfl fun _ _ => asQuad_basis _

theorem wire_error_three (Z : CommonFormat 3 N) :
    WireAdmissible Z b q ε noG ↔ Admissible (coeff3 N) (shared3 N) (asTriple N Z) b q ε noG := by
  rw [WireAdmissible,← common_diagonal_three]
  symm
  apply transport_iff (asTriple N) (cubeCells N)
  exact format_coord (I := fun _ : Fin 3 => Fin N) (cubeCells N) (tripleCoeff N)

theorem wire_error_four (Z : CommonFormat 4 N) :
    WireAdmissible Z b q ε noG ↔ Admissible (coeff4 N) (shared4 N) (asQuad N Z) b q ε noG := by
  rw [WireAdmissible,← common_diagonal_four]
  symm
  apply transport_iff (asQuad N) (hyperCells N)
  exact format_coord (I := fun _ : Fin 4 => Fin N) (hyperCells N) (quadCoeff N)

theorem wire_domain_three (ha : 0 < a) (hb : a < 1) :
    wireMaximum (trianglePlacement ha hb h) noG N m b q ε =
      actualPrices a noG N m b q ε h := by
  ext C
  constructor
  · rintro ⟨k,hk,t,ad,top⟩
    refine ⟨k,hk,fun i => toTerm (t i),?_,?_⟩
    · rw [wire_error_three,map_sum] at ad
      simp only [toTerm_output]
      exact ad
    · simp_rw [fun i => toTerm_cost (t i) ha hb h]
      exact top
  · rintro ⟨k,hk,t,ad,top⟩
    refine ⟨k,hk,fun i => (t i).asWire,?_,?_⟩
    · rw [wire_error_three,map_sum]
      simp only [Term.asWire_output]
      exact ad
    · simp_rw [Term.asWire_cost]
      exact top

theorem wire_domain_four (P : Fin 4 ↪ Plane) :
    wireSingle P noG N 0 q ε = layoutPrices (layoutOf P) noG N q ε := by
  ext C
  constructor
  · rintro ⟨t,ad,top⟩
    let T := toQuadTerm t
    obtain ⟨a,b,c,x,y,z⟩ := T.pos
    refine ⟨T.a,T.b,T.c,T.p,T.q,T.r,T.maps,a,b,c,x,y,z,?_,(toQuadTerm_cost t P).trans top⟩
    rw [wire_error_four] at ad
    rwa [show T.maps.output = _ from toQuadTerm_output t]
  · rintro ⟨a,b,c,x,y,z,t,ha,hb,hc,hx,hy,hz,ad,top⟩
    let T : QuadTerm N := ⟨a,b,c,x,y,z,⟨ha,hb,hc,hx,hy,hz⟩,t⟩
    refine ⟨T.asWire,?_,(T.asWire_cost P).trans top⟩
    rw [wire_error_four,T.asWire_output]
    exact ad

theorem wire_budget (t : Fin m → CommonWire 3 N) (hq : 1 ≤ q) (he : 0 ≤ ε)
    (ad : WireAdmissible (∑ i, (t i).output) b q ε noG) :
    retain N b ε ≤ ∑ i, capacity ((t i).input.widthAt {0,2})
      ((t i).input.widthAt {1,2}) ((t i).input.widthAt {0,1}) := by
  apply tensor_error_budget (noG := noG) (q := q)
    (fun i => (toTerm (t i)).maps) hq he
  rw [wire_error_three,map_sum] at ad
  simp only [toTerm_output]
  exact ad

theorem wire_Q (P : Fin 4 ↪ Plane) (hn : 1 ≤ N) (hq : 1 ≤ q)
    (he : 0 ≤ ε) (hs : ε < 1) (noG : Bool) (small : layoutOf P ∈ region (retain N 0 ε)) :
    let R := retain N 0 ε
    IsLeast (wireSingle P noG N 0 q ε) (routeLength (layoutOf P)*B R) ∧
    ∀ L : CommonWire 4 N, WireAdmissible L.output 0 q ε noG →
      (L.cost P = routeLength (layoutOf P)*B R ↔
        L.input.widthAt {0,1} = R ∧ L.input.widthAt {1,2} = R ∧ L.input.widthAt {2,3} = R ∧
        L.input.widthAt {0,2} = 1 ∧ L.input.widthAt {1,3} = 1 ∧ L.input.widthAt {0,3} = 1) := by
  intro R
  rw [wire_domain_four]
  have opt := Q hn hq he hs noG (layoutOf P) small
  refine ⟨opt,?_⟩
  intro L ad
  rw [← toQuadTerm_cost]
  let t := toQuadTerm L
  obtain ⟨a,b,c,x,y,z⟩ := t.pos
  change t.cost _ = _ ↔ t.a = R ∧ t.b = R ∧ t.c = R ∧ t.p = 1 ∧ t.q = 1 ∧ t.r = 1
  constructor
  · intro eq
    apply Q_unique hn hq he hs (layoutOf P) small t.maps a b c x y z (noG := noG)
    · rw [wire_error_four] at ad
      rwa [show t.maps.output = _ from toQuadTerm_output L]
    · change IsLeast _ (t.cost (layoutOf P))
      rw [eq]
      exact opt
  · rintro ⟨l,m,d,p,r,s⟩
    rw [QuadTerm.cost,cost4,l,m,d,p,r,s,B_one,routeLength]
    ring

