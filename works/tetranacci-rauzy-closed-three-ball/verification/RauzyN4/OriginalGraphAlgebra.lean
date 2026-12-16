import RauzyN4.OriginalGraphPaths
import RauzyN4.PathWordOperations

/-! The spanning-tree generator words are bound to the actual original
path classes, not just to endpoint counts or an abelian incidence matrix. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common.ParentGraphs
open Data OccurrenceData FillingData FillingChecks PathWords
set_option maxHeartbeats 4000000

@[simp] theorem stem_zero (p : ParentId) (b : Bool) : stem p b 0=Path.refl (base p) := by
  have h0 := (tree_checked (graphId p b)).2.1
  have hz : stemTarget (graphId p b) 0=0 := by
    have h := ((tree_checked (graphId p b)).1 0).1
    rw [h0] at h
    have he : FillingData.finish (graphId p b) 0 []=stemTarget (graphId p b) 0 :=
      of_decide_eq_true ((Bool.and_eq_true _ _).mp h).2
    exact he.symm
  have hcheck : walkChecked (graphId p b) 0 0 (stemWord (graphId p b) 0)=true := by
    have h := ((tree_checked (graphId p b)).1 0).1
    rwa [hz] at h
  have he := PathWords.path_word_congr (graph p b) 0 0
    (show PathWords.checked (graph p b) 0 0 (stemWord (graphId p b) 0)=true by rwa [checked_binding])
    (checked_nil (graph p b) 0) h0
  apply Path.ext
  funext t
  exact congrArg (fun q => q t) he

theorem stem_word (p : ParentId) (b : Bool) (v : VertexId)
    (h : walkChecked (graphId p b) 0 v (stemWord (graphId p b) v)=true) :
    path p b 0 v (stemWord (graphId p b) v) h=stem p b v := by
  apply Path.ext
  funext t
  rfl

theorem root_based_class (p : ParentId) (b : Bool) (q : Path (base p) (base p)) :
    PathWords.based (graph p b) (stem p b) (v:=0) (z:=0) q=PathWords.classOf q := by
  unfold PathWords.based
  rw [stem_zero]
  apply PathWords.classOf_eq_iff.mpr
  have he : (Path.refl (base p)).symm=Path.refl (base p) := by apply Path.ext; funext t; rfl
  rw [he]
  exact ((Path.Homotopic.refl_trans q).hcomp (Path.Homotopic.refl _)).trans (Path.Homotopic.trans_refl q)

theorem canonical_edge (p : ParentId) (b : Bool) (e : EdgeSlot) :
    ((graph p b).edge (canonicalSlot (graphId p b) e)).cast
      (congrArg (point p b) ((canonicalSlot_checked (graphId p b) e).2.1).symm)
      (congrArg (point p b) ((canonicalSlot_checked (graphId p b) e).2.2).symm)=
        (graph p b).edge e := by
  apply Path.ext
  funext t
  apply Subtype.ext
  change FillingGeometry.physicalValue (edgeId (graphId p b) (canonicalSlot (graphId p b) e)) t=
    FillingGeometry.physicalValue (edgeId (graphId p b) e) t
  rw [(canonicalSlot_checked (graphId p b) e).1]

/-- Written tree whiskers realize the precise based edge, including padded
physical duplicates, which are never promoted to extra free generators. -/
theorem edge_loop_path (p : ParentId) (b : Bool) (e : EdgeSlot) :
    ∃ h : walkChecked (graphId p b) 0 0 (edgeLoopWord (graphId p b) e)=true,
      (path p b 0 0 (edgeLoopWord (graphId p b) e) h).Homotopic
        (((stem p b (source (graphId p b) e)).trans ((graph p b).edge e)).trans
          (stem p b (target (graphId p b) e)).symm) := by
  let g := graphId p b
  let a : EdgeSlot × Bool := (canonicalSlot g e,true)
  have hs : walkChecked g 0 (source g e) (stemWord g (source g e))=true := by
    have h := ((tree_checked g).1 (source g e)).1
    rwa [((tree_checked g).2.2.1 e).1] at h
  have ht : walkChecked g 0 (target g e) (stemWord g (target g e))=true := by
    have h := ((tree_checked g).1 (target g e)).1
    rwa [((tree_checked g).2.2.1 e).2.1] at h
  obtain ⟨h,H⟩ := PathWords.whisker_word (graph p b) (stem p b) a
    ((canonicalSlot_checked g e).2.1).symm ((canonicalSlot_checked g e).2.2).symm
    (stemWord g (source g e)) (stemWord g (target g e))
    (by rwa [checked_binding]) (by rwa [checked_binding])
  have h' : walkChecked g 0 0 (edgeLoopWord g e)=true := by
    change walkChecked g 0 0 (stemWord g (source g e)++[a]++FreeGroup.invRev (stemWord g (target g e)))=true
    rwa [checked_binding] at h
  refine ⟨h',?_⟩
  change (path p b 0 0 (edgeLoopWord g e) h').Homotopic
    (((path p b 0 (source g e) (stemWord g (source g e)) hs).trans
      (((graph p b).edge (canonicalSlot g e)).cast _ _)).trans
      (path p b 0 (target g e) (stemWord g (target g e)) ht).symm) at H
  rw [stem_word,stem_word,canonical_edge] at H
  exact H

theorem edge_loop_class (p : ParentId) (b : Bool) (e : EdgeSlot)
    (h : walkChecked (graphId p b) 0 0 (edgeLoopWord (graphId p b) e)=true) :
    classOf (path p b 0 0 (edgeLoopWord (graphId p b) e) h)=
      edgeClass (graph p b) (stem p b) e := by
  obtain ⟨_,H⟩ := edge_loop_path p b e
  exact classOf_eq_iff.mpr H

theorem zero_edge_class (p : ParentId) (b : Bool) (e : EdgeSlot) (he : edgeLabel (graphId p b) e=0) :
    edgeClass (graph p b) (stem p b) e=1 := by
  obtain ⟨h,H⟩ := edge_loop_path p b e
  have hred : FreeGroup.reduce (edgeLoopWord (graphId p b) e)=[] := by
    have hh := ((tree_checked (graphId p b)).2.2.1 e).2.2.2
    simpa only [he,ite_true] using hh
  have hn := closed_word_null_of_reduce (graph p b) (stem p b) 0 (edgeLoopWord (graphId p b) e)
    (by rwa [checked_binding]) hred
  rw [← edge_loop_class p b e h]
  exact classOf_eq_iff.mpr hn

def generatorValue (p : ParentId) (b : Bool) (n : ℕ) : LoopClass (base p) :=
  if n=0 then 1 else edgeClass (graph p b) (stem p b)
    (generatorSlot (graphId p b) ⟨(n-1)%13,Nat.mod_lt _ (by decide)⟩)

@[simp] theorem generatorValue_zero (p : ParentId) (b : Bool) : generatorValue p b 0=1 := by
  simp only [generatorValue,ite_true]

theorem generatorValue_succ (p : ParentId) (b : Bool) (i : Fin 13) :
    generatorValue p b (i.val+1)=edgeClass (graph p b) (stem p b) (generatorSlot (graphId p b) i) := by
  simp only [generatorValue,Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel,Nat.mod_eq_of_lt i.isLt]

theorem edge_class_label (p : ParentId) (b : Bool) (e : EdgeSlot) :
    edgeClass (graph p b) (stem p b) e=generatorValue p b (edgeLabel (graphId p b) e) := by
  by_cases he : edgeLabel (graphId p b) e=0
  · rw [he,generatorValue_zero]
    exact zero_edge_class p b e he
  · have hh := ((tree_checked (graphId p b)).2.2.1 e).2.2.2
    rw [if_neg he] at hh
    obtain ⟨i,hi,hslot⟩ := hh
    rw [← hi,generatorValue_succ,hslot]

theorem eval_word_label (p : ParentId) (b : Bool) (w : EdgeWord) :
    evalWord (graph p b) (stem p b) w=Relator.eval (generatorValue p b) (wordLabel (graphId p b) w) := by
  unfold wordLabel
  rw [Relator.eval_reduce]
  induction w with
  | nil => simp only [List.flatMap_nil,evalWord_nil,Relator.eval_nil]
  | cons a w ih =>
    rw [List.flatMap_cons,Relator.eval_append,evalWord_cons,ih,edge_class_label]
    by_cases he : edgeLabel (graphId p b) a.1=0
    · simp only [he,ite_true,generatorValue_zero,Relator.eval_nil,inv_one,ite_self,one_mul]
    · rw [if_neg he,Relator.eval_singleton]

theorem closed_path_label (p : ParentId) (b : Bool) (w : EdgeWord)
    (h : walkChecked (graphId p b) 0 0 w=true) :
    classOf (path p b 0 0 w h)=Relator.eval (generatorValue p b) (wordLabel (graphId p b) w) := by
  rw [← root_based_class p b (path p b 0 0 w h)]
  change based (graph p b) (stem p b) (PathWords.path (graph p b) 0 0 w _)=_
  rw [path_class,eval_word_label]

theorem rank_le_thirteen : ∀ g : GraphId,rank g ≤ 13 := by decide

end RauzyN4.Coloured.Common.ParentGraphs
