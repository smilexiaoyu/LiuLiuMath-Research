import RauzyN4.GraphFiniteWalks
import RauzyN4.ContinuousLoopSubdivision

/-! Global gluing: each original subpath is replaced inside its actual star;
each joining pair of radial pieces is reduced on the common elementary edge.
The quotient equalities below denote endpoint-fixed continuous homotopies,
not equality of images or assumptions about a graph lifting. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.AbstractGraph
set_option maxHeartbeats 3000000
variable {V : Type*} [DecidableEq V]
variable (R : V → V → Prop)

/-- Pull a path into the star using membership of its ENTIRE trace. -/
def starPath (v : V) {x y : Realization R} (p : Path x y)
    (hx : x ∈ star R v) (hy : y ∈ star R v) (hp : ∀ t,p t ∈ star R v) :
    Path (⟨x,hx⟩ : star R v) ⟨y,hy⟩ where
  toFun t := ⟨p t,hp t⟩
  continuous_toFun := p.continuous.subtype_mk _
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

theorem star_segment (v : V) {x y : Realization R} (p : Path x y)
    (hx : x ∈ star R v) (hy : y ∈ star R v) (hp : ∀ t,p t ∈ star R v) :
    p.Homotopic ((radial R v x hx).trans (radial R v y hy).symm) := by
  let ps := starPath R v p hx hy hp
  let incl : C(star R v,Realization R) := ⟨Subtype.val,continuous_subtype_val⟩
  have hh := (local_path_normal_form R v ps).map incl
  have he : ps.map incl.continuous=p := by apply Path.ext; funext t; rfl
  have hn : (localNormalPath R v ⟨x,hx⟩ ⟨y,hy⟩).map incl.continuous=
      (radial R v x hx).trans (radial R v y hy).symm := by
    rw [localNormalPath,Path.map_trans]
    rfl
  rwa [he,hn] at hh

abbrev StarSubdivision (f : C(I,Realization R)) := LoopSubdivision.CoverSubdivision f (star R)

namespace StarSubdivision
variable {R} {f : C(I,Realization R)}
variable (D : StarSubdivision R f)

def atStart (n : ℕ) : f (D.time n) ∈ star R (D.label n) :=
  D.covers n _ ⟨le_rfl,D.monotone (Nat.le_succ n)⟩

def atEnd (n : ℕ) : f (D.time (n+1)) ∈ star R (D.label n) :=
  D.covers n _ ⟨D.monotone (Nat.le_succ n),le_rfl⟩

def spoke (n : ℕ) : Path (f (D.time n)) (vertexPoint R (D.label n)) :=
  radial R (D.label n) _ (atStart D n)

def endSpoke (n : ℕ) : Path (f (D.time (n+1))) (vertexPoint R (D.label n)) :=
  radial R (D.label n) _ (atEnd D n)

def nextAdj (n : ℕ) : Adj R (D.label n) (D.label (n+1)) :=
  adjacent_of_common_star R (atEnd D n) (atStart D (n+1))

def walk : (n : ℕ) → FiniteWalk R (D.label 0) (D.label n)
  | 0 => .nil _
  | n+1 => (walk n).snoc (nextAdj D n)

def prefixPath (n : ℕ) : Path (f (D.time 0)) (f (D.time n)) :=
  (LoopSubdivision.concatenateTime D.time n).map f.continuous

theorem prefix_succ (n : ℕ) : prefixPath D (n+1)=(prefixPath D n).trans (D.piece n) := by
  rw [prefixPath,LoopSubdivision.concatenateTime,Path.map_trans]
  rfl

theorem piece_local_normal (n : ℕ) :
    (D.piece n).Homotopic ((spoke D n).trans (endSpoke D n).symm) :=
  star_segment R (D.label n) (D.piece n) (atStart D n) (atEnd D n) (D.piece_mem n)

end StarSubdivision

namespace GraphGluing
abbrev Q {X : Type*} [TopologicalSpace X] (x y : X) := Path.Homotopic.Quotient x y

private theorem cancel_left {X : Type*} [TopologicalSpace X] {x y z : X}
    (p : Q x y) (q : Q y z) : p.symm.trans (p.trans q)=q := by
  rw [← Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

private theorem cancel_right {X : Type*} [TopologicalSpace X] {x y z : X}
    (p : Q x y) (q : Q x z) : p.trans (p.symm.trans q)=q := by
  rw [← Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

private theorem frame_compose {X : Type*} [TopologicalSpace X] {x y z a b c : X}
    (r0 : Q x a) (r1 : Q y b) (r2 : Q z c) (p : Q x y) (q : Q y z) :
    (r0.symm.trans (p.trans q)).trans r2=
      ((r0.symm.trans p).trans r1).trans ((r1.symm.trans q).trans r2) := by
  simp only [Path.Homotopic.Quotient.trans_assoc,cancel_right]

variable {R} {f : C(I,Realization R)} (D : StarSubdivision R f)
open StarSubdivision

theorem framed_piece (n : ℕ) :
    (((spoke D n).symm.trans (D.piece n)).trans (spoke D (n+1))).Homotopic
      (elementary R (nextAdj D n)) := by
  have hp := Path.Homotopic.Quotient.eq.mpr (piece_local_normal D n)
  have hb := Path.Homotopic.Quotient.eq.mpr (radial_bridge R (atEnd D n) (atStart D (n+1)))
  apply Path.Homotopic.Quotient.eq.mp
  simp only [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm] at hp hb ⊢
  rw [hp,cancel_left]
  exact hb

theorem framed_prefix (n : ℕ) :
    (((spoke D 0).symm.trans (prefixPath D n)).trans (spoke D n)).Homotopic (walk D n).path := by
  apply Path.Homotopic.Quotient.eq.mp
  induction n with
  | zero =>
    change ((Path.Homotopic.Quotient.mk (spoke D 0)).symm.trans
      (Path.Homotopic.Quotient.refl _)).trans (Path.Homotopic.Quotient.mk (spoke D 0))=_
    rw [Path.Homotopic.Quotient.trans_refl,Path.Homotopic.Quotient.symm_trans]
    rfl
  | succ n ih =>
    have hs := Path.Homotopic.Quotient.eq.mpr (framed_piece D n)
    have hw := Path.Homotopic.Quotient.eq.mpr (FiniteWalk.path_snoc (walk D n) (nextAdj D n))
    simp only [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm] at ih hs hw ⊢
    rw [prefix_succ,Path.Homotopic.Quotient.mk_trans,frame_compose]
    rw [ih,hs]
    exact hw.symm

/-- Exact finite concatenation, after all intermediate nonvertex points
have been eliminated from the word by real rel-endpoint homotopies. -/
theorem prefix_normal_form (n : ℕ) :
    (prefixPath D n).Homotopic (((spoke D 0).trans (walk D n).path).trans (spoke D n).symm) := by
  have h := Path.Homotopic.Quotient.eq.mpr (framed_prefix D n)
  have hh := congrArg (fun q : Q (vertexPoint R (D.label 0)) (vertexPoint R (D.label n)) =>
    (Path.Homotopic.Quotient.mk (spoke D 0)).trans
      (q.trans (Path.Homotopic.Quotient.mk (spoke D n)).symm)) h
  apply Path.Homotopic.Quotient.eq.mp
  simpa only [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc,cancel_right,Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl] using hh

end GraphGluing
end RauzyN4.AbstractGraph
