import RauzyN4.PathWordSubstitution

/-! Edge-word substitution homotopies do not require global choices of paths
to every graph vertex. This intrinsic version also applies to disconnected
graphs and isolated padding vertices; it never assumes a geometric path lift. -/
noncomputable section
open Set
namespace RauzyN4.PathWords
set_option maxHeartbeats 4000000
variable {V E X : Type*} [DecidableEq V] [TopologicalSpace X]
variable (D : Graph V E X)

theorem append_homotopy_intrinsic (v z q : V) (a b : Word E)
    (ha : checked D v z a=true) (hb : checked D z q b=true)
    (hab : checked D v q (a++b)=true) :
    (path D v q (a++b) hab).Homotopic ((path D v z a ha).trans (path D z q b hb)) := by
  induction a generalizing v with
  | nil =>
    have hv : v=z := of_decide_eq_true ((Bool.and_eq_true _ _).mp ha).2
    subst z
    exact (Path.Homotopic.refl_trans (path D v q b hb)).symm
  | cons c a ih =>
    have hv := checked_start D ha
    subst v
    have ht := checked_tail D ha
    have htt := checked_tail D hab
    have hh := ih (stop D c) ht htt
    change (path D (start D c) q (c::(a++b)) hab).Homotopic _
    rw [path_cons,path_cons]
    exact ((Path.Homotopic.refl (oriented D c)).hcomp hh).trans
      (Path.Homotopic.trans_assoc (oriented D c) (path D (stop D c) z a ht) (path D z q b hb)).symm

private theorem reverse_composition {a b c : X} (p : Path a b) (q : Path b c) :
    (q.symm.trans p.symm).Homotopic (p.trans q).symm := by
  let P := Path.Homotopic.Quotient.mk p
  let Q := Path.Homotopic.Quotient.mk q
  have cancel {x y z : X} (r : Path.Homotopic.Quotient x y) (s : Path.Homotopic.Quotient y z) :
      r.symm.trans (r.trans s)=s := by
    rw [← Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.symm_trans,Path.Homotopic.Quotient.refl_trans]
  have h : (P.trans Q).trans (Q.symm.trans P.symm)=Path.Homotopic.Quotient.refl a := by
    rw [Path.Homotopic.Quotient.trans_assoc,← Path.Homotopic.Quotient.trans_assoc Q Q.symm,
      Path.Homotopic.Quotient.trans_symm,Path.Homotopic.Quotient.refl_trans,Path.Homotopic.Quotient.trans_symm]
  have hh := congrArg (fun r => (P.trans Q).symm.trans r) h
  apply Path.Homotopic.Quotient.eq.mp
  change Q.symm.trans P.symm=(P.trans Q).symm
  simpa only [cancel,Path.Homotopic.Quotient.trans_refl] using hh

theorem inverse_single_intrinsic (a : Letter E)
    (h : checked D (stop D a) (start D a) (FreeGroup.invRev [a])=true) :
    (path D (stop D a) (start D a) (FreeGroup.invRev [a]) h).Homotopic (oriented D a).symm := by
  rcases a with ⟨e,b⟩
  cases b
  · change ((D.edge e).trans (Path.refl _)).Homotopic (D.edge e).symm.symm
    rw [Path.symm_symm]
    exact Path.Homotopic.trans_refl _
  · exact Path.Homotopic.trans_refl _

theorem inverse_homotopy_intrinsic (v z : V) (a : Word E)
    (ha : checked D v z a=true) (hi : checked D z v (FreeGroup.invRev a)=true) :
    (path D z v (FreeGroup.invRev a) hi).Homotopic (path D v z a ha).symm := by
  induction a generalizing v with
  | nil =>
    have hv : v=z := of_decide_eq_true ((Bool.and_eq_true _ _).mp ha).2
    subst z
    exact Path.Homotopic.refl _
  | cons c a ih =>
    have hv := checked_start D ha
    subst v
    have ht := checked_tail D ha
    have hit := checked_inverse D ht
    have hic := checked_inverse D (checked_single D c)
    have hab : checked D z (start D c) (FreeGroup.invRev a++FreeGroup.invRev [c])=true := by
      have h := hi
      rw [FreeGroup.invRev_cons] at h
      exact h
    have happ := append_homotopy_intrinsic D z (stop D c) (start D c)
      (FreeGroup.invRev a) (FreeGroup.invRev [c]) hit hic hab
    have heq := path_word_congr D z (start D c) hi hab (FreeGroup.invRev_cons)
    rw [heq,path_cons]
    exact (happ.trans ((ih (stop D c) ht hit).hcomp (inverse_single_intrinsic D c hic))).trans
      (reverse_composition (oriented D c) (path D (stop D c) z a ht))

variable {V' E' : Type*} [DecidableEq V'] (D' : Graph V' E' X) (R : Replacement D D')

theorem Replacement.signed_homotopy_intrinsic (a : Letter E) : (oriented D a).Homotopic
    ((path D' (R.vertex (start D a)) (R.vertex (stop D a)) (R.signedWord D D' a) (R.signed_checked D D' a)).cast
      (R.point_eq (start D a)) (R.point_eq (stop D a))) := by
  rcases a with ⟨e,b⟩
  cases b
  · have h0 := (R.homotopy e).symm₂
    have hi := inverse_homotopy_intrinsic D' (R.vertex (D.source e)) (R.vertex (D.target e))
      (R.word e) (R.check e) (checked_inverse D' (R.check e))
    have h1 := homotopic_cast hi.symm (R.point_eq (D.target e)) (R.point_eq (D.source e))
    rw [cast_symm_path] at h1
    exact h0.trans h1
  · exact R.homotopy e

theorem Replacement.path_homotopy_intrinsic (v z : V) (w : Word E) (h : checked D v z w=true) :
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
      apply Path.ext; funext t; exact R.point_eq v
    exact ⟨(Path.Homotopy.refl (path D v v [] h)).cast rfl he⟩
  | cons a w ih =>
    have hv := checked_start D h
    subst v
    have ht := checked_tail D h
    have htail := ih (stop D a) z ht
    have ha := R.signed_homotopy_intrinsic D D' a
    have happ := append_homotopy_intrinsic D' (R.vertex (start D a)) (R.vertex (stop D a)) (R.vertex z)
      (R.signedWord D D' a) (R.expand D D' w) (R.signed_checked D D' a) (R.expand_checked D D' _ _ w ht)
      (R.expand_checked D D' _ _ (a::w) h)
    have happ' := homotopic_cast happ (R.point_eq (start D a)) (R.point_eq z)
    rw [cast_trans_paths _ _ (R.point_eq (start D a)) (R.point_eq (stop D a)) (R.point_eq z)] at happ'
    rw [path_cons]
    exact (ha.hcomp htail).trans happ'.symm

end RauzyN4.PathWords
