import RauzyN4.IncidenceFramedPaths

/-! Global unsplitting: continuous incidence-graph paths reduce to words in
ORIGINAL edge labels, not just elementary subdivision labels. Internal spokes
cancel in the path groupoid, with endpoints and inverse traversals retained. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.PathWords
variable {V E X Y : Type*} [DecidableEq V] [TopologicalSpace X] [TopologicalSpace Y]

theorem checker_ext (D : Graph V E X) (D' : Graph V E Y)
    (hs : ∀ e,D.source e=D'.source e) (ht : ∀ e,D.target e=D'.target e)
    (v z : V) (w : Word E) : checked D v z w=checked D' v z w := by
  have hstart (a : Letter E) : start D a=start D' a := by simp only [start,hs,ht]
  have hstop (a : Letter E) : stop D a=stop D' a := by simp only [stop,hs,ht]
  have hv : ∀ v w,valid D v w=valid D' v w := by
    intro v w
    induction w generalizing v with
    | nil => rfl
    | cons a w ih => simp only [valid,hstart,hstop,ih]
  have hf : ∀ v w,finish D v w=finish D' v w := by
    intro v w
    induction w generalizing v with
    | nil => rfl
    | cons a w ih => simp only [finish,hstop,ih]
  simp only [checked,hv,hf]

end RauzyN4.PathWords

namespace RauzyN4.AbstractGraph.Incidence
set_option maxHeartbeats 4000000
variable {V E X : Type*} [DecidableEq V] [DecidableEq E] [TopologicalSpace X]
variable (D : PathWords.Graph V E X)

theorem framedWord_checked {a b : Node (V := V) (E := E)} (w : FiniteWalk (relation D) a b) :
    PathWords.checked (framedGraph D) a b w.word=true := by
  rw [PathWords.checker_ext (framedGraph D) (elementaryGraph (relation D)) (fun _ => rfl) (fun _ => rfl)]
  exact w.word_checked

def framedWord {a b : Node (V := V) (E := E)} (w : FiniteWalk (relation D) a b) :
    Path (vertexNode D (vertexAnchor D a)) (vertexNode D (vertexAnchor D b)) :=
  PathWords.path (framedGraph D) a b w.word (framedWord_checked D w)

private theorem q_cancel_spoke {Y : Type*} [TopologicalSpace Y] {a b c : Y}
    (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c) : p.symm.trans (p.trans q)=q := by
  rw [← Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.symm_trans,Path.Homotopic.Quotient.refl_trans]

theorem framedWord_cons {a b c : Node (V := V) (E := E)}
    (h : Adj (relation D) a b) (w : FiniteWalk (relation D) b c) :
    framedWord D (.cons h w)=(framedStep D h).trans (framedWord D w) := by
  have hc : PathWords.checked (framedGraph D) a c ((⟨(a,b),h⟩,true)::w.word)=true := by
    simpa only [FiniteWalk.word] using framedWord_checked D (FiniteWalk.cons h w)
  apply Path.ext
  funext t
  change PathWords.realize (framedGraph D) a ((⟨(a,b),h⟩,true)::w.word) ((Bool.and_eq_true _ _).mp hc).1 t=_
  rw [PathWords.realize_cons_apply,Path.trans_apply]
  split_ifs <;> rfl

theorem framedWord_class {a b : Node (V := V) (E := E)} (w : FiniteWalk (relation D) a b) :
    Path.Homotopic.Quotient.mk (framedWord D w)=
      ((Path.Homotopic.Quotient.mk (vertexSpoke D a)).trans (Path.Homotopic.Quotient.mk w.path)).trans
        (Path.Homotopic.Quotient.mk (vertexSpoke D b)).symm := by
  induction w with
  | nil a =>
    change Path.Homotopic.Quotient.refl (vertexNode D (vertexAnchor D a))=_
    simp only [FiniteWalk.path,Path.Homotopic.Quotient.mk_refl,Path.Homotopic.Quotient.trans_refl,
      Path.Homotopic.Quotient.trans_symm]
  | @cons a b c h w ih =>
    rw [framedWord_cons]
    change (Path.Homotopic.Quotient.mk (framedStep D h)).trans
      (Path.Homotopic.Quotient.mk (framedWord D w))=_
    rw [ih]
    simp only [framedStep,FiniteWalk.path,Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc,q_cancel_spoke]

/-- At original vertices the outer spokes are constant and disappear. -/
theorem framedWord_original_endpoints (a b : V) (w : FiniteWalk (relation D) (Sum.inl a) (Sum.inl b)) :
    (framedWord D w).Homotopic w.path := by
  let q : Path.Homotopic.Quotient (vertexNode D a) (vertexNode D b) := Path.Homotopic.Quotient.mk w.path
  have hh : Path.Homotopic.Quotient.mk (framedWord D w)=
      ((Path.Homotopic.Quotient.refl (vertexNode D a)).trans q).trans
      (Path.Homotopic.Quotient.refl (vertexNode D b)) := framedWord_class D w
  have h0 := congrArg (fun z : Path.Homotopic.Quotient (vertexNode D a) (vertexNode D b) =>
      z.trans (Path.Homotopic.Quotient.refl (vertexNode D b))) (Path.Homotopic.Quotient.refl_trans q)
  exact Path.Homotopic.Quotient.eq.mp (hh.trans (h0.trans (Path.Homotopic.Quotient.trans_refl q)))


theorem continuous_path_original_edge_word (a b : V)
    (p : Path (vertexNode D a) (vertexNode D b)) :
    ∃ u : PathWords.Word E,∃ hu : PathWords.checked (abstractGraph D) a b u=true,
      p.Homotopic (PathWords.path (abstractGraph D) a b u hu) := by
  obtain ⟨w,hw⟩ := arbitrary_vertex_path_finite_walk (relation D) (Sum.inl a) (Sum.inl b) p
  let R := collapseReplacement D
  have hr := R.path_homotopy_intrinsic (framedGraph D) (abstractGraph D) (Sum.inl a) (Sum.inl b)
    w.word (framedWord_checked D w)
  refine ⟨R.expand (framedGraph D) (abstractGraph D) w.word,
    R.expand_checked (framedGraph D) (abstractGraph D) (Sum.inl a) (Sum.inl b) w.word (framedWord_checked D w),?_⟩
  exact (hw.trans (framedWord_original_endpoints D a b w).symm).trans hr

end RauzyN4.AbstractGraph.Incidence
