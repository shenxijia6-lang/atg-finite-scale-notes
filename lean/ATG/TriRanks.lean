import ATG.DeletedExample
import ATG.ExactModels

/-! Actual singleton cuts, before and after applying complex maps. -/
namespace ATG
open Finset TensorProduct Matrix
noncomputable section

variable {x y z N : ℕ}

theorem wires3_coord (u : Pair x z) (v : Pair z y) (w : Pair x y) :
    coordinates3 _ _ _ (wires3 x y z) (u,v,w) =
      if u.1 = w.1 ∧ u.2 = v.1 ∧ v.2 = w.2 then 1 else 0 := by
  obtain ⟨i,k⟩ := u
  obtain ⟨k',j⟩ := v
  obtain ⟨i',j'⟩ := w
  simp only [wires3,map_sum,Finset.sum_apply,coordinates3_pure,basis_apply,Prod.mk.injEq]
  rw [sum_eq_single i]
  swap; · intro a _ ha; simp [Ne.symm ha]
  swap; · simp
  rw [sum_eq_single j]
  swap; · intro a _ ha; simp [Ne.symm ha]
  swap; · simp
  rw [sum_eq_single k]
  · simp only [and_true,and_self,eq_self]
    split_ifs <;> simp_all
  · intro a _ ha; simp [Ne.symm ha]
  · simp

theorem full_cut_rows {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (M : Matrix X Y ℂ) (f : X → Y) (h : ∀ i j, M i (f j) = if i = j then 1 else 0) :
    M.rank = Fintype.card X := by
  apply le_antisymm M.rank_le_card_height
  have e : M.submatrix id f = 1 := by
    ext i j; rw [Matrix.one_apply]; exact h i j
  have t := M.rank_submatrix_le id f
  rwa [e,Matrix.rank_one] at t

theorem wires3_ranks (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    cuts3 (coordinates3 _ _ _ (wires3 x y z)) = (x*z,y*z,x*y) := by
  have i : Fin x := ⟨0,hx⟩
  have j : Fin y := ⟨0,hy⟩
  have k : Fin z := ⟨0,hz⟩
  unfold cuts3
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [← show Fintype.card (Pair x z) = x*z by simp [Pair]]
    apply full_cut_rows _ (fun a => ((a.2,j),(a.1,j)))
    rintro ⟨u,v⟩ ⟨w,t⟩
    simp [wires3_coord]
  · rw [← show Fintype.card (Pair z y) = y*z by simp [Pair,mul_comm]]
    apply full_cut_rows _ (fun a => ((i,a.1),(i,a.2)))
    rintro ⟨u,v⟩ ⟨w,t⟩
    simp [wires3_coord,eq_comm]
  · rw [← show Fintype.card (Pair x y) = x*y by simp [Pair]]
    apply full_cut_rows _ (fun a => ((k,a.2),(a.1,k)))
    rintro ⟨u,v⟩ ⟨w,t⟩
    simp [wires3_coord,eq_comm]

theorem shared3_ranks (N : ℕ) :
    cuts3 (coordinates3 _ _ _ (shared3 N)) = (N,N,N) := by
  have e (i j k : Fin N) : coordinates3 _ _ _ (shared3 N) (i,j,k) =
      (diagonal3 N (i,j,k) : ℂ) := shared3_coeff N (i,j,k)
  unfold cuts3
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    (apply rank_full_rows _ (fun j => (j,j)); intro i j; simp [e,diagonal3,diag3,eq_comm])

theorem square_input_cuts (a h : ℝ) (hz : 0 < z) :
    cuts3 (coordinates3 _ _ _ (wires3 z z z)) = cuts3 (coordinates3 _ _ _ (shared3 (z^2))) ∧
    cost3 a h z z z = Delta a h * B (z^2) := by
  rw [wires3_ranks hz hz hz,shared3_ranks,← pow_two]
  exact ⟨rfl,(square_cut_cost a h z).2⟩
