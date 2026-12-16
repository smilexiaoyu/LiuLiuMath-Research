import RauzyN4.PathWordOperations

/-! Replace every graph edge by a checked path with the same original
endpoints. Edgewise endpoint-fixed homotopies give a homotopy of EVERY
finite word. No inverse to a graph realization or graph embedding is used. -/
noncomputable section
open Set
namespace RauzyN4.PathWords
set_option maxHeartbeats 4000000
variable {V E V' E' X : Type*} [DecidableEq V] [DecidableEq V'] [TopologicalSpace X]
variable (D : Graph V E X) (D' : Graph V' E' X)

theorem cast_trans_paths {a b c a' b' c' : X} (p : Path a b) (q : Path b c)
    (ha : a'=a) (hb : b'=b) (hc : c'=c) :
    (p.trans q).cast ha hc=(p.cast ha hb).trans (q.cast hb hc) := by
  subst a'; subst b'; subst c'; rfl

theorem cast_symm_path {a b a' b' : X} (p : Path a b) (ha : a'=a) (hb : b'=b) :
    p.symm.cast hb ha=(p.cast ha hb).symm := by
  subst a'; subst b'; rfl

theorem homotopic_cast {a b a' b' : X} {p q : Path a b} (h : p.Homotopic q)
    (ha : a'=a) (hb : b'=b) : (p.cast ha hb).Homotopic (q.cast ha hb) := by
  obtain ⟨H⟩ := h
  exact ⟨H.pathCast ha hb⟩

structure Replacement where
  vertex : V → V'
  point_eq : ∀ v,D.point v=D'.point (vertex v)
  word : E → Word E'
  check : ∀ e,checked D' (vertex (D.source e)) (vertex (D.target e)) (word e)=true
  homotopy : ∀ e,(D.edge e).Homotopic
    ((path D' (vertex (D.source e)) (vertex (D.target e)) (word e) (check e)).cast
      (point_eq (D.source e)) (point_eq (D.target e)))

variable (R : Replacement D D')

def Replacement.signedWord (a : Letter E) : Word E' := if a.2 then R.word a.1 else FreeGroup.invRev (R.word a.1)
def Replacement.expand (w : Word E) : Word E' := w.flatMap (R.signedWord D D')

theorem Replacement.signed_checked (a : Letter E) :
    checked D' (R.vertex (start D a)) (R.vertex (stop D a)) (R.signedWord D D' a)=true := by
  rcases a with ⟨e,b⟩
  cases b
  · exact checked_inverse D' (R.check e)
  · exact R.check e

theorem checked_tail {v z : V} {a : Letter E} {w : Word E} (h : checked D v z (a::w)=true) :
    checked D (stop D a) z w=true := by
  have hv := (Bool.and_eq_true _ _).mp h |>.1
  exact (Bool.and_eq_true _ _).mpr ⟨((Bool.and_eq_true _ _).mp hv).2,((Bool.and_eq_true _ _).mp h).2⟩

theorem checked_start {v z : V} {a : Letter E} {w : Word E} (h : checked D v z (a::w)=true) : v=start D a := by
  have hv := (Bool.and_eq_true _ _).mp h |>.1
  exact of_decide_eq_true ((Bool.and_eq_true _ _).mp hv).1

theorem Replacement.expand_checked (v z : V) (w : Word E) (h : checked D v z w=true) :
    checked D' (R.vertex v) (R.vertex z) (R.expand D D' w)=true := by
  induction w generalizing v z with
  | nil =>
    have hz : v=z := of_decide_eq_true ((Bool.and_eq_true _ _).mp h).2
    subst z
    exact checked_nil D' _
  | cons a w ih =>
    have hv := checked_start D h
    have ht := checked_tail D h
    have hh := ih (stop D a) z ht
    rw [hv]
    exact checked_append D' (R.signed_checked D D' a) hh

theorem path_cons (a : Letter E) (z : V) (w : Word E) (h : checked D (start D a) z (a::w)=true) :
    path D (start D a) z (a::w) h=(oriented D a).trans (path D (stop D a) z w (checked_tail D h)) := by
  apply Path.ext
  funext t
  rfl

variable {base : X} (stem : ∀ v,Path base (D'.point v))

include stem in
theorem Replacement.signed_homotopy (a : Letter E) : (oriented D a).Homotopic
    ((path D' (R.vertex (start D a)) (R.vertex (stop D a)) (R.signedWord D D' a) (R.signed_checked D D' a)).cast
      (R.point_eq (start D a)) (R.point_eq (stop D a))) := by
  rcases a with ⟨e,b⟩
  cases b
  · have h0 := (R.homotopy e).symm₂
    have hi := inverse_path_homotopy D' stem (R.vertex (D.source e)) (R.vertex (D.target e))
      (R.word e) (R.check e) (checked_inverse D' (R.check e))
    have h1 := homotopic_cast hi.symm (R.point_eq (D.target e)) (R.point_eq (D.source e))
    rw [cast_symm_path] at h1
    exact h0.trans h1
  · exact R.homotopy e

include stem in
theorem Replacement.path_homotopy (v z : V) (w : Word E) (h : checked D v z w=true) :
    (path D v z w h).Homotopic
      ((path D' (R.vertex v) (R.vertex z) (R.expand D D' w) (R.expand_checked D D' v z w h)).cast
        (R.point_eq v) (R.point_eq z)) := by
  induction w generalizing v z with
  | nil =>
    have hz : v=z := of_decide_eq_true ((Bool.and_eq_true _ _).mp h).2
    subst z
    have he : path D v v [] h=
        ((path D' (R.vertex v) (R.vertex v) (R.expand D D' []) (R.expand_checked D D' v v [] h)).cast
          (R.point_eq v) (R.point_eq v)) := by
      apply Path.ext
      funext t
      exact R.point_eq v
    exact ⟨(Path.Homotopy.refl (path D v v [] h)).cast rfl he⟩
  | cons a w ih =>
    have hv := checked_start D h
    subst v
    have ht := checked_tail D h
    have htail := ih (stop D a) z ht
    have ha := R.signed_homotopy D D' stem a
    have happ := append_path_homotopy D' stem (R.vertex (start D a)) (R.vertex (stop D a)) (R.vertex z)
      (R.signedWord D D' a) (R.expand D D' w) (R.signed_checked D D' a) (R.expand_checked D D' _ _ w ht)
      (R.expand_checked D D' _ _ (a::w) h)
    have happ' := homotopic_cast happ (R.point_eq (start D a)) (R.point_eq z)
    rw [cast_trans_paths _ _ (R.point_eq (start D a)) (R.point_eq (stop D a)) (R.point_eq z)] at happ'
    rw [path_cons]
    exact (ha.hcomp htail).trans happ'.symm

end RauzyN4.PathWords
