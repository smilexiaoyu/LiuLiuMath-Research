import RauzyN4.GridBoundaryCancellation

noncomputable section
open Classical
open scoped ContinuousMap
namespace RauzyN4.ActualPathGrid
open GridBoundaryCancellation
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
universe u
variable {X : Type u} [TopologicalSpace X]

def word {a x y : X} (α : Path a x) (p : Path x y) (β : Path a y) : FundamentalGroup X a :=
  ((Path.Homotopic.Quotient.mk α).trans (Path.Homotopic.Quotient.mk p)).trans
    (Path.Homotopic.Quotient.mk β).symm

theorem word_trans {a x y z : X} (α : Path a x) (β : Path a y) (γ : Path a z)
    (p : Path x y) (q : Path y z) :
    word α (p.trans q) γ = word β q γ * word α p β := by
  simp only [word, FundamentalGroup.mul_def, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk β).symm
    (Path.Homotopic.Quotient.mk β), Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

theorem word_refl {a x : X} (α : Path a x) : word α (Path.refl x) α = 1 := by
  simp only [word, Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl,
    Path.Homotopic.Quotient.trans_symm, FundamentalGroup.one_def]

theorem word_symm {a x y : X} (α : Path a x) (β : Path a y) (p : Path x y) :
    word β p.symm α = (word α p β)⁻¹ := by
  apply eq_inv_iff_mul_eq_one.mpr
  rw [← word_trans α β α p p.symm]
  simp only [word, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl,
    FundamentalGroup.one_def]

/-- No arbitrary path connectivity premise: actual grid edges provide all
paths from the initial vertex to every vertex. -/
def initialPath {n : ℕ} (x : Fin (n+1) → X)
    (P : ∀ i : Fin n, Path (x i.castSucc) (x i.succ)) :
    ∀ i : Fin (n+1), Path (x 0) (x i) :=
  Fin.induction (Path.refl _) (fun i q => q.trans (P i))

structure Grid (n m : ℕ) where
  point : Fin (n+1) → Fin (m+1) → X
  horizontal : ∀ i : Fin n, ∀ j, Path (point i.castSucc j) (point i.succ j)
  vertical : ∀ i, ∀ j : Fin m, Path (point i j.castSucc) (point i j.succ)

namespace Grid
variable {n m : ℕ} (d : Grid (X := X) n m)

def anchors (i : Fin (n+1)) (j : Fin (m+1)) : Path (d.point 0 0) (d.point i j) :=
  (initialPath (d.point 0) (d.vertical 0) j).trans
    (initialPath (fun k => d.point k j) (fun k => d.horizontal k j) i)

def row (j : Fin (m+1)) : Path (d.point 0 j) (d.point (Fin.last n) j) :=
  Path.concat (fun i => d.point i j) (fun i => d.horizontal i j)

def column (i : Fin (n+1)) : Path (d.point i 0) (d.point i (Fin.last m)) :=
  Path.concat (d.point i) (d.vertical i)

def face (i : Fin n) (j : Fin m) : Path (d.point i.castSucc j.castSucc)
    (d.point i.castSucc j.castSucc) :=
  (d.horizontal i j.castSucc).trans ((d.vertical i.succ j).trans
    ((d.horizontal i j.succ).symm.trans (d.vertical i.castSucc j).symm))

def outer : Path (d.point 0 0) (d.point 0 0) :=
  (d.row 0).trans ((d.column (Fin.last n)).trans
    ((d.row (Fin.last m)).symm.trans (d.column 0).symm))

end Grid

theorem word_concat {a : X} (n : ℕ) (x : Fin (n+1) → X)
    (P : ∀ i : Fin n, Path (x i.castSucc) (x i.succ)) (α : ∀ i, Path a (x i)) :
    word (α 0) (Path.concat x P) (α (Fin.last n)) =
      reverseProduct (fun i => word (α i.castSucc) (P i) (α i.succ)) := by
  induction n with
  | zero => simpa [Path.concat_zero, reverseProduct] using word_refl (α 0)
  | succ n ih =>
    rw [Path.concat_succ, word_trans _ (α (Fin.last n).castSucc)]
    have hh := ih (fun i => x i.castSucc) (fun i => P i.castSucc) (fun i => α i.castSucc)
    simp only [Fin.castSucc_zero] at hh
    exact (congrArg (fun z : FundamentalGroup X a =>
      word (α (Fin.last n).castSucc) (P (Fin.last n)) (α (Fin.last (n+1))) * z) hh).trans (by rfl)


/-- The label around a physical square is the noncommutative defect of its
two boundary routes, with one and the same set of anchor paths. -/
theorem word_square {a x00 x10 x01 x11 : X}
    (α : Path a x00) (β : Path a x10) (γ : Path a x11) (δ : Path a x01)
    (b : Path x00 x10) (r : Path x10 x11) (t : Path x01 x11) (l : Path x00 x01) :
    word α (b.trans (r.trans (t.symm.trans l.symm))) α =
      (word δ t γ * word α l δ)⁻¹ * (word β r γ * word α b β) := by
  rw [word_trans α β α, word_trans β γ α, word_trans γ δ α,
    word_symm δ γ t, word_symm α δ l]
  simp only [mul_inv_rev, mul_assoc]

theorem word_of_refl_class {a : X} (α : Path a a)
    (hα : (Path.Homotopic.Quotient.mk α : FundamentalGroup X a) = (1 : FundamentalGroup X a))
    (p : Path a a) : word α p α = Path.Homotopic.Quotient.mk p := by
  change ((Path.Homotopic.Quotient.mk α).trans
    (Path.Homotopic.Quotient.mk p)).trans (Path.Homotopic.Quotient.mk α).symm = _
  rw [hα]
  simp only [FundamentalGroup.one_def, Path.Homotopic.Quotient.refl_trans]
  exact Path.Homotopic.Quotient.trans_refl _

theorem Grid.anchors_zero {n m : ℕ} (d : Grid (X := X) n m) :
    (Path.Homotopic.Quotient.mk (d.anchors 0 0) : FundamentalGroup X (d.point 0 0)) = (1 : FundamentalGroup X (d.point 0 0)) := by
  change Path.Homotopic.Quotient.mk ((Path.refl _).trans (Path.refl _)) = _
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.refl_trans, FundamentalGroup.one_def]

end RauzyN4.ActualPathGrid
