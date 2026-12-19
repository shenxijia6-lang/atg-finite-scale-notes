import ATG.LabelExpansion
import ATG.SpectralInput

/-! The domains of the cited results. Work over all finite placements,
not one chosen finite set. Inserting unit factors (including relabelling
the old sites and their bases) preserves the extended logarithmic value.
There is no assumption about dilation or agreement on general arrays. -/
namespace ATG
open Finset
open scoped Classical
noncomputable section

variable {K S T : Type} [Field K] [Fintype S] [Nonempty S] [Fintype T] [Nonempty T]

theorem placedSemi_positive_iff (P : S ↪ Plane) :
    0 < placedSemi P ↔ 2 ≤ Fintype.card S := by
  rw [show 2 ≤ Fintype.card S ↔ 1 < Fintype.card S from Iff.rfl,
    Fintype.one_lt_card_iff_nontrivial]
  constructor
  · intro hp
    by_contra ne
    have sub : Subsingleton S := not_nontrivial_iff_subsingleton.mp ne
    obtain ⟨s⟩ := ‹Nonempty S›
    have h : Set.range P = {P s} := by
      ext x
      exact ⟨by rintro ⟨t,rfl⟩; rw [sub.elim t s]; simp,
        by rintro rfl; exact Set.mem_range_self _⟩
    rw [placedSemi,h,finite_semi (by simp) (by simp),semi_singleton] at hp
    exact lt_irrefl _ hp
  · intro ns
    obtain ⟨s,t,ne⟩ := exists_pair_ne S
    have d : 0 < length (P s) (P t) := by
      rw [length_dist,dist_pos]
      intro eq
      apply ne
      apply P.injective
      exact Prod.ext (congrArg (fun x => x (0 : Fin 2)) eq)
        (congrArg (fun x => x (1 : Fin 2)) eq)
    rw [placedSemi,finite_semi (Set.finite_range P) (Set.range_nonempty P)]
    rw [← semi_pair] at d
    exact d.trans_le (semi_mono (Set.finite_range P) (by simp)
      (by simp [Set.insert_subset_iff]))

structure PlaneValues (K : Type) [Field K] where
  scale : ∀ {S : Type} [Fintype S] [Nonempty S], (P : S ↪ Plane) → 0 < placedSemi P → ℝ
  pos : ∀ {S : Type} [Fintype S] [Nonempty S] (P : S ↪ Plane) (p : 0 < placedSemi P),
    0 < scale P p
  point : ∀ {S : Type} [Fintype S] [Nonempty S], (P : S ↪ Plane) → 0 < placedSemi P → ArrayPoint K S

def PlaneValues.evaluate (H : PlaneValues K) (P : S ↪ Plane)
    {I : S → Type} [∀ s, Fintype (I s)] (X : Cells I → K) : EReal :=
  if X = 0 then ⊥ else if p : 0 < placedSemi P then
    ((H.scale P p * bits ((H.point P p).value X) : ℝ) : EReal) else 0

omit [Fintype S] [Fintype T] [Nonempty S] [Nonempty T] in
def extendSites {I : S → Type} {J : T → Type} (e : S ↪ T) (f : ∀ s, J (e s) ≃ I s)
    (X : Cells I → K) : Cells J → K :=
  fun w => X (fun s => f s (w (e s)))

structure CompatiblePlane (K : Type) [Field K] extends PlaneValues K where
  trivial : ∀ {S T : Type} [Fintype S] [Nonempty S] [Fintype T] [Nonempty T]
    (P : S ↪ Plane) (Q : T ↪ Plane) (e : S ↪ T), (∀ s, Q (e s) = P s) →
    ∀ {I : S → Type} {J : T → Type} [∀ s, Fintype (I s)] [∀ t, Fintype (J t)]
      (f : ∀ s, J (e s) ≃ I s), (∀ t, t ∉ Set.range e → Fintype.card (J t) = 1) →
    ∀ X : Cells I → K, toPlaneValues.evaluate Q (extendSites e f X) = toPlaneValues.evaluate P X
  binary : ∀ {S : Type} [Fintype S] [Nonempty S] (P : S ↪ Plane) (Y : LabelFamily S)
    (i : Fin Y.count), (Y.readers i).card = 2 → Y.d i = 2 →
      toPlaneValues.evaluate P ((Y.single i).array (K := K)) = (Y.weights P i : EReal)

/-- A §1.1–1.2 together with the ordinary existence statement. The
finite error comparison is derived separately from 8.1. -/
structure PlanarLaws : Prop where
  inhabited : Nonempty (CompatiblePlane ℂ)
  label : ∀ (H : CompatiblePlane ℂ) {S : Type} [Fintype S] [Nonempty S]
      (P : S ↪ Plane) (Y : LabelFamily S) (i : Fin Y.count),
      H.evaluate P ((Y.single i).array (K := ℂ)) = (Y.weights P i : EReal)

