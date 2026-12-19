import ATG.PlaneSystems

/-! A §5.1 and 5.8. These definitions specify the *hypothesis* of the
external comparison theorems. They are not used to infer existence. -/
namespace ATG
open Finset Filter
open scoped Classical
noncomputable section

def DyadicEntry (x : ℚ) := ∃ b : ℕ, ∃ z : ℤ, x = z / (2:ℚ)^b

-- A dyadic number with height ≤ h can be written over 2^h.
def HeightAtMost (h : ℕ) (x : ℚ) :=
  (∃ z : ℤ, x = z / (2:ℚ)^h) ∧ |x| ≤ (2:ℚ)^h

variable {S : Type} [Fintype S] {I J : S → Type}

def separateCopies (l n : ℕ) (Y : Cells J → ℚ) :
    Cells (fun s => Fin l × (Fin n → J s)) → ℚ :=
  fun w => if ∃ j : Fin l, ∀ s, (w s).1 = j then arrayPower Y n (fun s => (w s).2) else 0

def ModularTest [∀ s, Fintype (J s)] (X : Cells I → ℚ) (Y : Cells J → ℚ)
    (ε : ℝ) (c H n : ℕ) :=
  ∃ l : ℕ, (l:ℝ) ≤ (2:ℝ)^(ε*n) ∧
    ∃ A : ∀ s, (Fin l × (Fin n → J s)) → (Fin n → I s) → ℚ,
      (∀ s i j, HeightAtMost (H*n) (A s i j)) ∧
      ∀ w, ∃ z : ℤ, |arrayPower X n w - arrayAct A (separateCopies l n Y) w -
        (2:ℚ)^(c*n) * z| ≤ ((2:ℚ)^(c*n))⁻¹

def DyadicOrder [∀ s, Fintype (J s)] (X : Cells I → ℚ) (Y : Cells J → ℚ) :=
  (∀ i, DyadicEntry (X i)) ∧ (∀ j, DyadicEntry (Y j)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ c : ℕ, 0 < c → ∃ H : ℕ, ∀ᶠ n in atTop, ModularTest X Y ε c H n

structure ModularPlane extends CompatiblePlane ℚ where
  respects : ∀ {S : Type} [Fintype S] [Nonempty S] (P : S ↪ Plane) (p : 0 < placedSemi P)
    {I J : S → Type} [∀ s, Fintype (I s)] [∀ s, Fintype (J s)]
    (X : Cells I → ℚ) (Y : Cells J → ℚ),
      DyadicOrder X Y → (toCompatiblePlane.point P p).value X ≤ (toCompatiblePlane.point P p).value Y

variable [Nonempty S] [∀ s, Fintype (I s)] [∀ s, Fintype (J s)]

theorem ArrayPoint.scalar_invariant {K : Type} [Field K] (φ : ArrayPoint K S)
    (X : Cells I → K) {c : K} (hc : c ≠ 0) : φ.value (c • X) = φ.value X := by
  let w : Cells (fun _ : S => Unit) := fun _ => ()
  let e := fun s : S => (Equiv.uniqueProd (I s) Unit).symm
  have v := φ.relabel (I := I) (J := fun s => Unit × I s) e
    (c • X) (arrayProduct (arrayCell w c) X) (by
      intro u
      have a : (fun s => (e s (u s)).1) = w := Subsingleton.elim _ _
      rw [arrayProduct,arrayCell,if_pos a]
      rfl)
  rwa [φ.mul,φ.cell w hc,one_mul] at v

theorem ModularPlane.on_representatives (M : ModularPlane) (P : S ↪ Plane)
    (p : 0 < placedSemi P) (X : Cells I → ℚ) (Y : Cells J → ℚ)
    {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (ord : DyadicOrder (a • X) (b • Y)) :
    (M.point P p).value X ≤ (M.point P p).value Y := by
  have h := M.respects P p _ _ ord
  rwa [ArrayPoint.scalar_invariant _ _ ha,ArrayPoint.scalar_invariant _ _ hb] at h

