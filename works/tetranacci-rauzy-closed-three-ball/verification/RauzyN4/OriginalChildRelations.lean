import RauzyN4.OriginalGraphPaths

/-! Every reconstructed original child relation is the pointwise affine
transport of a complete original CHILD library loop, with identical parameter.
Its whole boundary, not merely its vertices, lies in that strict child. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common.ParentGraphs
open Data OccurrenceData FillingData FillingChecks
set_option maxHeartbeats 4000000

def childMap (r : RelationId) : C(Carrier (loopParent (relationChild r)),Carrier (relationParent r)) :=
  ⟨fun x => ⟨stepMap (relationRow r) x.val,by
    change _ ∈ contact (parentId (relationParent r))
    rw [contact_graph]
    refine mem_iUnion₂.mpr ⟨relationRow r,(relation_checked r).1,x.val,?_,rfl⟩
    rw [(relation_checked r).2.1]
    exact x.property⟩,
    ((continuous_branchAffine _).comp continuous_subtype_val).subtype_mk _⟩

theorem child_edge_values (r : RelationId) (e : EdgeSlot) (t : I) :
    (graph (relationParent r) true).edge (relationEdgeMap r e) t=
      childMap r ((graph (loopParent (relationChild r)) false).edge e t) := by
  apply Subtype.ext
  change FillingGeometry.physicalValue (edgeId (assembly (relationParent r)) (relationEdgeMap r e)) t=
    stepMap (relationRow r) (FillingGeometry.physicalValue (edgeId (library (loopParent (relationChild r))) e) t)
  have h := (relation_checked r).2.2.1 e
  simp only [FillingGeometry.physicalValue,h.1,h.2.1,h.2.2.1,h.2.2.2,ite_true,Bool.false_eq_true,ite_false,
    proj_add,proj_integerM,stepMap,branchAffine,H_add,add_assoc]

theorem child_base (r : RelationId) : point (relationParent r) true (relationStart r)=
    childMap r (base (loopParent (relationChild r))) := by
  apply Subtype.ext
  change vertexValue (relationParent r) true (relationStart r)=stepMap (relationRow r)
    (vertexValue (loopParent (relationChild r)) false 0)
  rw [vertexValue_eq,vertexValue_eq]
  have hn := (relation_checked r).2.2.2.1 0
  rw [(relation_checked r).2.2.2.2.1] at hn
  exact rationalPoint_affine hn

/-- Endpoint proof and all interior parameter values are both bound. -/
theorem relation_values (r : RelationId) (t : I) : childWordPath r t=
    childMap r (libraryLoop (relationChild r) t) := by
  have hw := (relation_checked r).2.2.2.2.2.2.2.1
  have hc : PathWords.checked (graph (loopParent (relationChild r)) false) 0 0 (loopWord (relationChild r))=true := by
    rw [checked_binding]
    exact (loop_checked (relationChild r)).2.2.1
  have ht : PathWords.checked (graph (relationParent r) true) (relationStart r) (relationStart r)
      ((loopWord (relationChild r)).map (fun a : EdgeSlot × Bool => (relationEdgeMap r a.1,a.2)))=true := by
    rw [checked_binding,← hw]
    exact (relation_checked r).2.2.2.2.2.2.2.2.1
  have hh := PathWords.path_values_map (graph (loopParent (relationChild r)) false) (graph (relationParent r) true)
    (relationEdgeMap r) (childMap r) (child_edge_values r) 0 0 (relationStart r) (relationStart r)
    (loopWord (relationChild r)) hc ht (child_base r) t
  have he := PathWords.path_word_congr (graph (relationParent r) true) (relationStart r) (relationStart r)
    (show PathWords.checked (graph (relationParent r) true) (relationStart r) (relationStart r) (relationWord r)=true by
      rw [checked_binding]; exact (relation_checked r).2.2.2.2.2.2.2.2.1) ht hw
  exact (congrArg (fun q => q t) he).trans hh

theorem original_child_loop_transport (r : RelationId) : childWordPath r=
    ((libraryLoop (relationChild r)).map (childMap r).continuous).cast (child_base r) (child_base r) := by
  apply Path.ext
  funext t
  exact relation_values r t

/-- The input needed for a strict-child hole: a full original loop and a
single actual child, not a union of several possible children. -/
theorem entire_relation_in_one_child (r : RelationId) (t : I) :
    (childWordPath r t:R4) ∈ stepMap (relationRow r) '' contact (parentId (loopParent (relationChild r))) := by
  rw [relation_values]
  exact ⟨(libraryLoop (relationChild r) t).val,(libraryLoop (relationChild r) t).property,rfl⟩

end RauzyN4.Coloured.Common.ParentGraphs
