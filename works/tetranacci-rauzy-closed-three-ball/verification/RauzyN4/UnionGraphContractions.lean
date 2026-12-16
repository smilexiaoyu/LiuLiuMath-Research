import RauzyN4.UnionGraphCertificate

/-! Exact graph-word semantics for finite union certificates. Each relation
is an affine image of an ALREADY proved original parent basis-loop disk. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common.UnionGraphs
open Cofaces Cofaces.Shared PathWords
set_option maxHeartbeats 5000000
namespace Certificate
variable (C : Certificate)

theorem stem_word (v : V) (h : C.raw.check 0 v (C.raw.stem v)=true) :
    C.path 0 v (C.raw.stem v) h=C.stem v := by ext t; rfl

theorem canonical_edge (e : E) :
    ((C.graph).edge (C.raw.canon e)).cast
      (congrArg C.point (C.geometry.2.2.2.2 e).2.1.symm)
      (congrArg C.point (C.geometry.2.2.2.2 e).2.2.symm)=C.graph.edge e := by
  apply Path.ext
  funext t
  apply Subtype.ext
  change keyValue (C.raw.key (C.raw.canon e)) t=keyValue (C.raw.key e) t
  rw [(C.geometry.2.2.2.2 e).1]

theorem edge_loop_path (e : E) : ∃ h : C.raw.check 0 0 (C.raw.edgeLoop e)=true,
    (C.path 0 0 (C.raw.edgeLoop e) h).Homotopic
      (((C.stem (C.raw.source e)).trans (C.graph.edge e)).trans (C.stem (C.raw.target e)).symm) := by
  have hs : C.raw.check 0 (C.raw.source e) (C.raw.stem (C.raw.source e))=true := by
    have h := (C.trees.1 (C.raw.source e)).1
    rwa [(C.trees.2.2.1 e).1] at h
  have ht : C.raw.check 0 (C.raw.target e) (C.raw.stem (C.raw.target e))=true := by
    have h := (C.trees.1 (C.raw.target e)).1
    rwa [(C.trees.2.2.1 e).2.1] at h
  let a : E × Bool := (C.raw.canon e,true)
  obtain ⟨h,H⟩ := PathWords.whisker_word C.graph C.stem a
    (C.geometry.2.2.2.2 e).2.1.symm (C.geometry.2.2.2.2 e).2.2.symm
    (C.raw.stem (C.raw.source e)) (C.raw.stem (C.raw.target e))
    (by rwa [C.checked_binding]) (by rwa [C.checked_binding])
  have h' : C.raw.check 0 0 (C.raw.edgeLoop e)=true := by
    change C.raw.check 0 0 (C.raw.stem (C.raw.source e)++[a]++FreeGroup.invRev (C.raw.stem (C.raw.target e)))=true
    rwa [C.checked_binding] at h
  refine ⟨h',?_⟩
  change (C.path 0 0 (C.raw.edgeLoop e) h').Homotopic
    (((C.path 0 (C.raw.source e) (C.raw.stem (C.raw.source e)) hs).trans
      ((C.graph.edge (C.raw.canon e)).cast _ _)).trans
      (C.path 0 (C.raw.target e) (C.raw.stem (C.raw.target e)) ht).symm) at H
  rwa [C.stem_word,C.stem_word,C.canonical_edge] at H

theorem edge_class_zero (e : E) (he : C.raw.label e=0) : edgeClass C.graph C.stem e=1 := by
  obtain ⟨h,hh⟩ := C.edge_loop_path e
  have hr : FreeGroup.reduce (C.raw.edgeLoop e)=[] := by
    simpa only [he,ite_true] using (C.trees.2.2.1 e).2.2.2
  have hn := closed_word_null_of_reduce C.graph C.stem 0 (C.raw.edgeLoop e)
    (by rwa [C.checked_binding]) hr
  have hh' := hn.symm.trans hh
  exact (classOf_eq_iff.mpr hh').symm

def generator (n : ℕ) : LoopClass (C.point 0) := if n=0 then 1 else
  edgeClass C.graph C.stem (C.raw.gen ⟨(n-1)%35,Nat.mod_lt _ (by decide)⟩)

@[simp] theorem generator_zero : C.generator 0=1 := by simp only [generator,ite_true]

theorem generator_succ (i : J) : C.generator (i.val+1)=edgeClass C.graph C.stem (C.raw.gen i) := by
  simp only [generator,Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel,Nat.mod_eq_of_lt i.isLt]

theorem edge_class_label (e : E) : edgeClass C.graph C.stem e=C.generator (C.raw.label e) := by
  by_cases he : C.raw.label e=0
  · rw [he,C.generator_zero]
    exact C.edge_class_zero e he
  · have h := (C.trees.2.2.1 e).2.2.2
    rw [if_neg he] at h
    obtain ⟨i,hi,hl,rfl⟩ := h
    rw [hl,C.generator_succ]

theorem word_class_label (w : W) : evalWord C.graph C.stem w=Relator.eval C.generator (C.raw.wordLabel w) := by
  unfold Raw.wordLabel
  rw [Relator.eval_reduce]
  induction w with
  | nil => simp only [List.flatMap_nil,evalWord_nil,Relator.eval_nil]
  | cons a w ih =>
    rw [List.flatMap_cons,Relator.eval_append,evalWord_cons,ih,C.edge_class_label]
    by_cases he : C.raw.label a.1=0
    · simp only [he,ite_true,C.generator_zero,Relator.eval_nil,inv_one,ite_self,one_mul]
    · rw [if_neg he,Relator.eval_singleton]

def relationMap (r : Relation) (hr : r ∈ C.raw.relations) :
    C(ParentGraphs.Carrier (FillingData.loopParent r.loop),C.Carrier) where
  toFun x := ⟨proj r.offset+x.val,mem_iUnion₂.mpr
    ⟨r.cell,(C.relations r hr).1,x,x.property,rfl⟩⟩
  continuous_toFun := (continuous_const.add continuous_subtype_val).subtype_mk _

theorem original_relation_null (r : Relation) (hr : r ∈ C.raw.relations) :
    (C.path r.start r.start r.word (C.relations r hr).2.2.2).Homotopic (Path.refl (C.point r.start)) := by
  let f := C.relationMap r hr
  have hv : C.point r.start=f (ParentGraphs.base (FillingData.loopParent r.loop)) := by
    apply Subtype.ext
    change Kernel.rationalPoint (C.raw.num r.start)=proj r.offset+_
    rw [(C.relations r hr).2.2.1,nodeNum,Occurrences.rationalPoint_translate]
    rfl
  have he (e : FillingData.EdgeSlot) (t : unitInterval) : C.graph.edge (r.edgeMap e) t=
      f ((ParentGraphs.graph (FillingData.loopParent r.loop) false).edge e t) := by
    apply Subtype.ext
    change keyValue (C.raw.key (r.edgeMap e)) t=proj r.offset+_
    rw [(C.relations r hr).2.1 e,member_edge_values]
    rfl
  have hp : C.path r.start r.start r.word (C.relations r hr).2.2.2=
      ((ParentGraphs.libraryLoop r.loop).map f.continuous).cast hv hv := by
    apply Path.ext
    funext t
    exact path_values_map (ParentGraphs.graph (FillingData.loopParent r.loop) false) C.graph
      r.edgeMap f he 0 0 r.start r.start (FillingData.loopWord r.loop)
      (by rw [ParentGraphs.checked_binding]; exact (FillingChecks.loop_checked r.loop).2.2.1)
      (by rw [C.checked_binding]; exact (C.relations r hr).2.2.2) hv t
  rw [hp]
  have hh := PathWords.homotopic_cast
    ((show (ParentGraphs.libraryLoop r.loop).Homotopic (Path.refl _) from ⟨GraphFilling.basisContraction r.loop⟩).map f) hv hv
  have hz : ((Path.refl (ParentGraphs.base (FillingData.loopParent r.loop))).map f.continuous).cast hv hv=
      Path.refl (C.point r.start) := by
    apply Path.ext
    funext t
    exact hv.symm
  rwa [hz] at hh

theorem relations_trivial : ∀ w ∈ C.raw.relators,Relator.eval C.generator w=1 := by
  intro w hw
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hw
  rw [← C.word_class_label]
  have h := C.original_relation_null r hr
  have he : based C.graph C.stem (C.path r.start r.start r.word (C.relations r hr).2.2.2)=
      based C.graph C.stem (Path.refl (C.point r.start)) := by
    apply classOf_eq_iff.mpr
    exact ((Path.Homotopic.refl (C.stem r.start)).hcomp h).hcomp (Path.Homotopic.refl _)
  rw [based_refl] at he
  change based C.graph C.stem (PathWords.path C.graph r.start r.start r.word _)=1 at he
  rwa [path_class] at he

theorem generators_trivial (i : Fin C.raw.rank) : C.generator (i.val+1)=1 :=
  Relator.generators_sound C.raw.rank C.raw.relators C.raw.steps C.eliminated C.generator C.relations_trivial i

theorem all_edges_trivial (e : E) : edgeClass C.graph C.stem e=1 := by
  rw [C.edge_class_label]
  by_cases he : C.raw.label e=0
  · rw [he,C.generator_zero]
  · have hpos : 0<C.raw.label e := Nat.pos_of_ne_zero he
    have hb := (C.trees.2.2.1 e).2.2.1
    let i : Fin C.raw.rank := ⟨C.raw.label e-1,by omega⟩
    have hi : i.val+1=C.raw.label e := by dsimp [i]; omega
    simpa only [hi] using C.generators_trivial i

theorem all_words_trivial (w : W) : evalWord C.graph C.stem w=1 := by
  induction w with
  | nil => exact evalWord_nil _ _
  | cons a w ih => rw [evalWord_cons,C.all_edges_trivial,ih]; simp

/-- A real original-carrier homotopy for every finite union-graph word. -/
theorem every_word_null (v : V) (w : W) (hw : C.raw.check v v w=true) :
    (C.path v v w hw).Homotopic (Path.refl (C.point v)) := by
  apply based_injective C.graph C.stem (v:=v) (z:=v)
  rw [based_refl]
  change based C.graph C.stem (PathWords.path C.graph v v w _)=1
  rw [path_class,C.all_words_trivial]

end Certificate
end RauzyN4.Coloured.Common.UnionGraphs
