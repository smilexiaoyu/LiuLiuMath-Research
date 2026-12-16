import RauzyN4.GraphEdgeBridges

/-! Typed finite directed elementary words and their Boolean endpoint-chain
certificates. The path is the existing PathWords realization, up to equality;
no pointwise-only or unparametrized substitute for a path is used. -/
noncomputable section
open Set
namespace RauzyN4.AbstractGraph
set_option maxHeartbeats 3000000
variable {V : Type*} [DecidableEq V]
variable (R : V → V → Prop)

abbrev DirectedStep := {ab : V × V // Adj R ab.1 ab.2}

def elementaryGraph : PathWords.Graph V (DirectedStep R) (Realization R) where
  point := vertexPoint R
  source e := e.val.1
  target e := e.val.2
  edge e := elementary R e.property

inductive FiniteWalk : V → V → Type _
  | nil (a : V) : FiniteWalk a a
  | cons {a b c : V} (edge : Adj R a b) (tail : FiniteWalk b c) : FiniteWalk a c

namespace FiniteWalk
variable {R}

def path : {a b : V} → FiniteWalk R a b → Path (vertexPoint R a) (vertexPoint R b)
  | _,_,.nil a => Path.refl (vertexPoint R a)
  | _,_,.cons h w => (elementary R h).trans (path w)

def append : {a b c : V} → FiniteWalk R a b → FiniteWalk R b c → FiniteWalk R a c
  | _,_,_,.nil _,v => v
  | _,_,_,.cons h w,v => .cons h (append w v)

def snoc {a b c : V} (w : FiniteWalk R a b) (h : Adj R b c) : FiniteWalk R a c :=
  append w (.cons h (.nil c))

theorem path_append {a b c : V} (w : FiniteWalk R a b) (v : FiniteWalk R b c) :
    (append w v).path.Homotopic (w.path.trans v.path) := by
  induction w with
  | nil a => exact (Path.Homotopic.refl_trans v.path).symm
  | cons h w ih =>
    exact ((Path.Homotopic.refl (elementary R h)).hcomp (ih v)).trans
      (Path.Homotopic.trans_assoc (elementary R h) w.path v.path).symm

theorem path_snoc {a b c : V} (w : FiniteWalk R a b) (h : Adj R b c) :
    (snoc w h).path.Homotopic (w.path.trans (elementary R h)) :=
  (path_append w (.cons h (.nil c))).trans
    ((Path.Homotopic.refl w.path).hcomp (Path.Homotopic.trans_refl (elementary R h)))

def word : {a b : V} → FiniteWalk R a b → PathWords.Word (DirectedStep R)
  | _,_,.nil _ => []
  | a,b,.cons (b := c) h w => (⟨(a,c),h⟩,true)::word w

theorem word_valid {a b : V} (w : FiniteWalk R a b) :
    PathWords.valid (elementaryGraph R) a w.word=true := by
  induction w with
  | nil a => rfl
  | cons h w ih =>
    simpa only [word,PathWords.valid,PathWords.start,PathWords.stop,elementaryGraph,ite_true,
      decide_true,Bool.true_and] using ih

theorem word_finish {a b : V} (w : FiniteWalk R a b) :
    PathWords.finish (elementaryGraph R) a w.word=b := by
  induction w with
  | nil a => rfl
  | cons h w ih => exact ih

theorem word_checked {a b : V} (w : FiniteWalk R a b) :
    PathWords.checked (elementaryGraph R) a b w.word=true := by
  rw [PathWords.checked,word_valid,word_finish]
  simp

theorem realize_word_value {a b : V} (w : FiniteWalk R a b) (t : unitInterval) :
    PathWords.realize (elementaryGraph R) a w.word w.word_valid t=w.path t := by
  induction w generalizing t with
  | nil a => rfl
  | cons h w ih =>
    change (((PathWords.oriented (elementaryGraph R) (⟨(_, _),h⟩,true)).cast _ _).trans
      (PathWords.realize (elementaryGraph R) _ w.word _)) t=
      ((elementary R h).trans w.path) t
    rw [Path.trans_apply,Path.trans_apply]
    split_ifs
    · rfl
    · exact ih _

theorem path_eq_checked_word {a b : V} (w : FiniteWalk R a b) :
    w.path=PathWords.path (elementaryGraph R) a b w.word w.word_checked := by
  apply Path.ext
  funext t
  exact (realize_word_value w t).symm

def cast {a b c d : V} (ha : c=a) (hb : d=b) (w : FiniteWalk R a b) : FiniteWalk R c d := by
  subst c; subst d; exact w

theorem path_cast {a b c d : V} (ha : c=a) (hb : d=b) (w : FiniteWalk R a b) :
    (w.cast ha hb).path=w.path.cast (congrArg (vertexPoint R) ha) (congrArg (vertexPoint R) hb) := by
  subst c; subst d; rfl

end FiniteWalk
end RauzyN4.AbstractGraph
