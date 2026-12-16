import RauzyN4.BoundedLoopTemplates
import RauzyN4.PathWordSubstitution

/-! Finite path algebra for the all-loop recursion. All algebraic changes
are actual endpoint-fixed homotopies in a specified carrier, and the only
non-fixed values remain single strictly H-scaled recursive square values. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.AllLoopFill
set_option maxHeartbeats 4000000
variable {S : Type*} [TopologicalSpace S] [DiscreteTopology S]
variable (D : BoundaryData S) (C : Carriers S) (s : S)
variable {X : Type*} [TopologicalSpace X] (f : C(X,R4)) (hf : ∀ x,f x ∈ C.K s)

/-- The homotopy is chosen inside X before being mapped; no ambient
homotopy is silently assumed to remain in the required original carrier. -/
def fixedTemplate {a b : X} {p q : Path a b} (h : p.Homotopic q) :
    Template D C s (p.map f.continuous) (q.map f.continuous) :=
  Template.constant (D:=D) (C:=C) ((Classical.choice h).map f) (fun x => hf _)

private theorem remove_backtrack {a b : X} (p q : Path a b) :
    ((p.trans q.symm).trans q).Homotopic p := by
  apply Path.Homotopic.Quotient.eq.mp
  simp only [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.symm_trans,Path.Homotopic.Quotient.trans_refl]

/-- A recursive disk for the difference loop supplies a path replacement.
The inserted/retracted backtracks lie in X and contain no further holes. -/
def replaceFromDifference {a b : X} (p q : Path a b)
    (T : Template D C s ((p.trans q.symm).map f.continuous) (Path.refl (f a))) :
    Template D C s (p.map f.continuous) (q.map f.continuous) := by
  let left := fixedTemplate D C s f hf (remove_backtrack p q).symm
  let right := fixedTemplate D C s f hf (Path.Homotopic.refl_trans q)
  let qfixed := fixedTemplate D C s f hf (Path.Homotopic.refl q)
  have hleft : ((p.trans q.symm).trans q).map f.continuous=
      ((p.trans q.symm).map f.continuous).trans (q.map f.continuous) := Path.map_trans _ _ _
  have hright : ((Path.refl a).trans q).map f.continuous=
      (Path.refl (f a)).trans (q.map f.continuous) := by rw [Path.map_trans]; rfl
  exact ((left.cast rfl hleft).trans (T.hcomp qfixed)).trans (right.cast hright rfl)

def concatPaths (x : ℕ → X) (p : ∀ n,Path (x n) (x (n+1))) : (n : ℕ) → Path (x 0) (x n)
  | 0 => Path.refl (x 0)
  | n+1 => (concatPaths x p n).trans (p n)

/-- A finite number of replacements yields one finite template; there is no
assumption that this number is bounded uniformly over all original loops. -/
def concatTemplates (x : ℕ → X) (p q : ∀ n,Path (x n) (x (n+1)))
    (T : ∀ n,Template D C s ((p n).map f.continuous) ((q n).map f.continuous)) :
    (n : ℕ) → Template D C s ((concatPaths x p n).map f.continuous)
      ((concatPaths x q n).map f.continuous)
  | 0 => fixedTemplate D C s f hf (Path.Homotopic.refl (Path.refl (x 0)))
  | n+1 => ((concatTemplates x p q T n).hcomp (T n)).cast
      (Path.map_trans _ _ _).symm (Path.map_trans _ _ _).symm

/-- Reusable finite telescoping identity in an arbitrary topological space. -/
theorem framed_concat (x y : ℕ → X) (r : ∀ n,Path (x n) (y n))
    (e : ∀ n,Path (y n) (y (n+1))) (n : ℕ) :
    (concatPaths x (fun k => ((r k).trans (e k)).trans (r (k+1)).symm) n).Homotopic
      (((r 0).trans (concatPaths y e n)).trans (r n).symm) := by
  apply Path.Homotopic.Quotient.eq.mp
  have cancel {a b c : X} (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c) :
      p.symm.trans (p.trans q)=q := by
    rw [← Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  induction n with
  | zero =>
    simp only [concatPaths,Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.mk_symm,Path.Homotopic.Quotient.trans_refl,Path.Homotopic.Quotient.trans_symm]
  | succ n ih =>
    simp only [concatPaths,Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm] at ih ⊢
    rw [ih]
    simp only [Path.Homotopic.Quotient.trans_assoc,cancel]

end RauzyN4.AllLoopFill
