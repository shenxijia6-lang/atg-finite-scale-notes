import ATG.WordBounds
import ATG.Questions

/-! The sufficient condition at the end of the three-point note
asks for a single exact restriction. Changing the alphabet or packing
parallel wires does not change this existence statement. -/
namespace ATG
open Real Finset
open scoped Classical
noncomputable section

variable {d N x y z : ℕ}

theorem LabelFamily.width_single {S : Type} (Y : LabelFamily S)
    (inj : Function.Injective Y.readers) (i : Fin Y.count) :
    Y.widthAt (Y.readers i) = Y.d i := by
  unfold widthAt
  rw [prod_eq_single_of_mem (⟨i,rfl⟩ : {j // Y.readers j = Y.readers i}) (mem_univ _)]
  intro j _ ne
  exact (ne (Subtype.ext (inj j.property))).elim

theorem Term.widths (t : Term N) :
    t.asWire.input.widthAt {0,2} = t.x ∧
    t.asWire.input.widthAt {1,2} = t.y ∧
    t.asWire.input.widthAt {0,1} = t.z := by
  have inj : Function.Injective t.wireInput.readers := by
    change Function.Injective ![({0,2} : Finset (Fin 3)),{1,2},{0,1}]
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  exact ⟨t.wireInput.width_single inj (0 : Fin 3),t.wireInput.width_single inj (1 : Fin 3),
    t.wireInput.width_single inj (2 : Fin 3)⟩

def wordExact (hd : 1 ≤ d) (n x y z : ℕ) : Prop :=
  ∃ L : WireTerm ((commonLabel (Fin 3) hd).localPower n),
    L.input.widthAt {0,2} = x ∧ L.input.widthAt {1,2} = y ∧ L.input.widthAt {0,1} = z ∧
      L.output = (commonLabel (Fin 3) hd).power n

theorem wordExact_iff (hd : 1 ≤ d) (n : ℕ) :
    wordExact hd n x y z ↔ 0 < x ∧ 0 < y ∧ 0 < z ∧
      ∃ t : Maps3 (d^n) x y z, t.output = shared3 (d^n) := by
  constructor
  · rintro ⟨L,rfl,rfl,rfl,eq⟩
    let T := toTerm (fromWords hd n L)
    refine ⟨T.pos.1,T.pos.2.1,T.pos.2.2,T.maps,?_⟩
    change (toTerm (fromWords hd n L)).maps.output = _
    rw [toTerm_output,← fromWords_output,eq,word_relabel,common_diagonal_three]
  · rintro ⟨p,q,r,t,eq⟩
    let T : Term (d^n) := ⟨x,y,z,⟨p,q,r⟩,t⟩
    refine ⟨onWords hd n T.asWire,T.widths.1,T.widths.2.1,T.widths.2.2,?_⟩
    apply (wordMap (Fin 3) hd n).injective
    apply (asTriple _).injective
    rw [onWords_output,Term.asWire_output,word_relabel,common_diagonal_three]
    exact eq

theorem wordExact_prices {a : ℝ} (ha : 0 < a) (hb : a < 1) (hd : 1 ≤ d)
    (n m b q : ℕ) (h : ℝ) :
    wordCost ha hb hd true n m b q 0 h = exactF a h (d^n) m := by
  rw [wordCost_eq,exactF_eq]

theorem word_322 (ex : wordExact (show 1 ≤ 4 by decide) 1 3 2 2) :
    ¬ endpointQuestion := by
  apply endpoint_consequence
  exact ((wordExact_iff _ _).mp ex).2.2.2

