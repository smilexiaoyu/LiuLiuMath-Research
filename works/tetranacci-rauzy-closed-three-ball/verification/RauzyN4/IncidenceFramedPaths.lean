import RauzyN4.IncidenceEdgeParameters
import RauzyN4.IntrinsicWordHomotopies

/-! Collapse the private incidence vertices without forgetting original edge
labels. The first two elementary legs cancel against fixed spokes; the third
leg contributes precisely its original edge, including loops and parallels. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.AbstractGraph.Incidence
set_option maxHeartbeats 4000000
variable {V E X : Type*} [DecidableEq V] [DecidableEq E] [TopologicalSpace X]
variable (D : PathWords.Graph V E X)

def vertexAnchor : Node (V := V) (E := E) → V
  | Sum.inl v => v
  | Sum.inr (e,_) => D.source e

def vertexSpoke (n : Node (V := V) (E := E)) :
    Path (vertexNode D (vertexAnchor D n)) (vertexPoint (relation D) n) :=
  match n with
  | Sum.inl v => Path.refl (vertexNode D v)
  | Sum.inr (e,false) => leg D e 0
  | Sum.inr (e,true) => (leg D e 0).trans (leg D e 1)

def framedStep {a b : Node (V := V) (E := E)} (h : Adj (relation D) a b) :
    Path (vertexNode D (vertexAnchor D a)) (vertexNode D (vertexAnchor D b)) :=
  ((vertexSpoke D a).trans (elementary (relation D) h)).trans (vertexSpoke D b).symm

def framedGraph : PathWords.Graph (Node (V := V) (E := E)) (DirectedStep (relation D)) (Space D) where
  point n := vertexNode D (vertexAnchor D n)
  source e := e.val.1
  target e := e.val.2
  edge e := framedStep D e.property

private theorem q_cancel_reverse {Y : Type*} [TopologicalSpace Y] {a b c : Y}
    (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c) : p.symm.trans (p.trans q)=q := by
  rw [← Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.symm_trans,Path.Homotopic.Quotient.refl_trans]

private theorem q_reverse_trans {Y : Type*} [TopologicalSpace Y] {a b c : Y}
    (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c) :
    (p.trans q).symm=q.symm.trans p.symm := by
  have h : (p.trans q).trans (q.symm.trans p.symm)=Path.Homotopic.Quotient.refl a := by
    simp only [Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc q q.symm,Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans,Path.Homotopic.Quotient.trans_symm]
  have hh := congrArg (fun r => (p.trans q).symm.trans r) h
  simpa only [q_cancel_reverse,Path.Homotopic.Quotient.trans_refl] using hh.symm

private theorem q_double_reverse {Y : Type*} [TopologicalSpace Y] {a b : Y}
    (p : Path.Homotopic.Quotient a b) : p.symm.symm=p := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk p => change Path.Homotopic.Quotient.mk p.symm.symm=Path.Homotopic.Quotient.mk p; rw [Path.symm_symm]

theorem framed_reverse {a b : Node (V := V) (E := E)}
    (h : Adj (relation D) a b) (h' : Adj (relation D) b a) :
    (framedStep D h').Homotopic (framedStep D h).symm := by
  have he : elementary (relation D) h'=(elementary (relation D) h).symm := by
    apply Path.ext
    funext t
    apply Subtype.ext
    exact line_reverse b a t
  apply Path.Homotopic.Quotient.eq.mp
  simp only [framedStep,he,Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,
    q_reverse_trans,q_double_reverse,Path.Homotopic.Quotient.trans_assoc]

/-- Each positive elementary leg has an original checked word. -/
theorem positive_leg_collapses (e : E) (j : Fin 3) :
    ∃ w : PathWords.Word E,∃ hw : PathWords.checked (abstractGraph D)
      (vertexAnchor D (edgeNodes D e j.castSucc)) (vertexAnchor D (edgeNodes D e j.succ)) w=true,
      (framedStep D (Or.inr (Or.inl ⟨e,j,rfl,rfl⟩))).Homotopic
        (PathWords.path (abstractGraph D) _ _ w hw) := by
  fin_cases j
  · refine ⟨[],by simp [PathWords.checked,PathWords.valid,PathWords.finish,vertexAnchor,edgeNodes],?_⟩
    change (((Path.refl _).trans (leg D e 0)).trans (leg D e 0).symm).Homotopic (Path.refl _)
    exact ((Path.Homotopic.refl_trans (leg D e 0)).hcomp (Path.Homotopic.refl _)).trans
      (Path.Homotopic.trans_symm (leg D e 0))
  · refine ⟨[],by simp [PathWords.checked,PathWords.valid,PathWords.finish,vertexAnchor,edgeNodes],?_⟩
    change (((leg D e 0).trans (leg D e 1)).trans ((leg D e 0).trans (leg D e 1)).symm).Homotopic (Path.refl _)
    exact Path.Homotopic.trans_symm _
  · refine ⟨[(e,true)],by simp [PathWords.checked,PathWords.valid,PathWords.finish,PathWords.start,
      PathWords.stop,vertexAnchor,edgeNodes,abstractGraph],?_⟩
    have he : (Path.refl (vertexNode D (D.target e))).symm=Path.refl (vertexNode D (D.target e)) := by
      apply Path.ext; funext t; rfl
    change ((edgePath D e).trans (Path.refl _).symm).Homotopic ((edgePath D e).trans (Path.refl _))
    rw [he]


theorem elementary_collapses {a b : Node (V := V) (E := E)} (h : Adj (relation D) a b) :
    ∃ w : PathWords.Word E,∃ hw : PathWords.checked (abstractGraph D) (vertexAnchor D a) (vertexAnchor D b) w=true,
      (framedStep D h).Homotopic (PathWords.path (abstractGraph D) _ _ w hw) := by
  rcases h with he|h|h
  · subst b
    refine ⟨[],PathWords.checked_nil (abstractGraph D) _,?_⟩
    have hi : elementary (relation D) (Or.inl rfl : Adj (relation D) a a)=Path.refl (vertexPoint (relation D) a) := by
      apply Path.ext; funext t; apply Subtype.ext; funext k
      change (1-(t:ℝ))*vertex a k+(t:ℝ)*vertex a k=vertex a k
      ring
    change (((vertexSpoke D a).trans _).trans (vertexSpoke D a).symm).Homotopic (Path.refl _)
    rw [hi]
    exact ((Path.Homotopic.trans_refl (vertexSpoke D a)).hcomp (Path.Homotopic.refl _)).trans
      (Path.Homotopic.trans_symm _)
  · obtain ⟨e,j,rfl,rfl⟩ := h
    exact positive_leg_collapses D e j
  · obtain ⟨e,j,rfl,rfl⟩ := h
    obtain ⟨w,hw,hh⟩ := positive_leg_collapses D e j
    refine ⟨FreeGroup.invRev w,PathWords.checked_inverse (abstractGraph D) hw,?_⟩
    have h0 := framed_reverse D (Or.inr (Or.inl ⟨e,j,rfl,rfl⟩)) (Or.inr (Or.inr ⟨e,j,rfl,rfl⟩))
    have h1 := PathWords.inverse_homotopy_intrinsic (abstractGraph D) _ _ w hw
      (PathWords.checked_inverse (abstractGraph D) hw)
    exact (h0.trans hh.symm₂).trans h1.symm

def collapseReplacement : PathWords.Replacement (framedGraph D) (abstractGraph D) where
  vertex := vertexAnchor D
  point_eq _ := rfl
  word e := (elementary_collapses D e.property).choose
  check e := (elementary_collapses D e.property).choose_spec.choose
  homotopy e := (elementary_collapses D e.property).choose_spec.choose_spec

end RauzyN4.AbstractGraph.Incidence
