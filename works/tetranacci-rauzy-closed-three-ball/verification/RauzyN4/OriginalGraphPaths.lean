import RauzyN4.FillingGraphChecks
import RauzyN4.FillingGraphGeometry
import RauzyN4.PathWordTransport

/-! Library and assembly paths use exactly the SAME original parent subtype
and the SAME base point. All padding remains a duplicate occurrence, never
a new mathematical edge, vertex, or free generator. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common.ParentGraphs
open Data OccurrenceData FillingData FillingChecks
set_option maxHeartbeats 4000000

abbrev I := unitInterval

abbrev graphId (p : ParentId) (b : Bool) : GraphId := if b then assembly p else library p

theorem graph_parent (p : ParentId) (b : Bool) : graphParent (graphId p b)=p := by
  cases b
  · exact (parent_checked p).1
  · exact (parent_checked p).2.1

theorem roots_same (p : ParentId) : vertexNum (assembly p) 0=vertexNum (library p) 0 := by
  have h := (parent_checked p).2.2.2.2.1 0
  rw [(parent_checked p).2.2.2.2.2.1] at h
  exact h

abbrev Carrier (p : ParentId) := Parents.K p

abbrev base (p : ParentId) : Carrier p :=
  ⟨FillingGeometry.vertex (library p) 0,by
    have h := FillingGeometry.vertex_in_carrier (library p) 0
    change _ ∈ contact (parentId (graphParent (library p))) at h
    rwa [(parent_checked p).1] at h⟩

abbrev vertexValue (p : ParentId) (b : Bool) (v : VertexId) : R4 :=
  if v=0 then (base p).val else FillingGeometry.vertex (graphId p b) v

theorem vertexValue_eq (p : ParentId) (b : Bool) (v : VertexId) :
    vertexValue p b v=FillingGeometry.vertex (graphId p b) v := by
  unfold vertexValue
  split_ifs with hv
  · subst v
    cases b
    · rfl
    · change Kernel.rationalPoint (vertexNum (library p) 0)=Kernel.rationalPoint (vertexNum (assembly p) 0)
      rw [roots_same]
  · rfl

abbrev point (p : ParentId) (b : Bool) (v : VertexId) : Carrier p :=
  ⟨vertexValue p b v,by
    rw [vertexValue_eq]
    have h := FillingGeometry.vertex_in_carrier (graphId p b) v
    change _ ∈ contact (parentId (graphParent (graphId p b))) at h
    rwa [graph_parent] at h⟩

@[simp] theorem point_zero (p : ParentId) (b : Bool) : point p b 0=base p := rfl

theorem edgeValue_mem (p : ParentId) (b : Bool) (e : EdgeSlot) (t : I) :
    FillingGeometry.physicalValue (edgeId (graphId p b) e) t ∈ Carrier p := by
  have h := FillingGeometry.edge_in_carrier (graphId p b) e t
  change _ ∈ contact (parentId (graphParent (graphId p b))) at h
  rwa [graph_parent] at h

abbrev graph (p : ParentId) (b : Bool) : PathWords.Graph VertexId EdgeSlot (Carrier p) where
  point := point p b
  source := source (graphId p b)
  target := target (graphId p b)
  edge e := {
    toFun := fun t => ⟨FillingGeometry.physicalValue (edgeId (graphId p b) e) t,edgeValue_mem p b e t⟩
    continuous_toFun := (FillingGeometry.physicalValue_continuous _).subtype_mk _
    source' := by
      apply Subtype.ext
      change FillingGeometry.physicalValue (edgeId (graphId p b) e) (VariableZipper.endParam 0)=vertexValue p b (source (graphId p b) e)
      rw [FillingGeometry.physicalValue_endpoint]
      rw [vertexValue_eq,FillingGeometry.vertex,((geometry_checked (graphId p b)).2.1 e).1]
    target' := by
      apply Subtype.ext
      change FillingGeometry.physicalValue (edgeId (graphId p b) e) (VariableZipper.endParam 1)=vertexValue p b (target (graphId p b) e)
      rw [FillingGeometry.physicalValue_endpoint]
      rw [vertexValue_eq,FillingGeometry.vertex,((geometry_checked (graphId p b)).2.1 e).2] }

theorem checked_binding (p : ParentId) (b : Bool) (v z : VertexId) (w : EdgeWord) :
    PathWords.checked (graph p b) v z w=walkChecked (graphId p b) v z w := by
  have hf : ∀ v w,PathWords.finish (graph p b) v w=FillingData.finish (graphId p b) v w := by
    intro v w
    induction w generalizing v with
    | nil => rfl
    | cons a w ih => exact ih _
  have hv : ∀ v w,PathWords.valid (graph p b) v w=FillingData.valid (graphId p b) v w := by
    intro v w
    induction w generalizing v with
    | nil => rfl
    | cons a w ih =>
      change (decide (v=PathWords.start (graph p b) a) && PathWords.valid (graph p b) (PathWords.stop (graph p b) a) w)=_
      rw [ih]
      rfl
  unfold PathWords.checked walkChecked
  rw [hf,hv]

abbrev path (p : ParentId) (b : Bool) (v z : VertexId) (w : EdgeWord)
    (h : walkChecked (graphId p b) v z w=true) : Path (point p b v) (point p b z) :=
  PathWords.path (graph p b) v z w (by rwa [checked_binding])

abbrev stem (p : ParentId) (b : Bool) (v : VertexId) : Path (base p) (point p b v) :=
  (path p b 0 (stemTarget (graphId p b) v) (stemWord (graphId p b) v)
    ((tree_checked (graphId p b)).1 v).1).cast rfl (by
      apply Subtype.ext
      change vertexValue p b v=vertexValue p b (stemTarget (graphId p b) v)
      rw [vertexValue_eq,vertexValue_eq,FillingGeometry.vertex,FillingGeometry.vertex,
        ((tree_checked (graphId p b)).1 v).2])

def libraryLoop (s : LoopId) : Path (base (loopParent s)) (base (loopParent s)) :=
  path (loopParent s) false 0 0 (loopWord s) (loop_checked s).2.2.1

def refinedLoop (s : LoopId) : Path (base (loopParent s)) (base (loopParent s)) :=
  path (loopParent s) true 0 0 (refinedLoopWord s) (loop_checked s).2.2.2.1

def childWordPath (r : RelationId) : Path (point (relationParent r) true (relationStart r))
    (point (relationParent r) true (relationStart r)) :=
  path (relationParent r) true (relationStart r) (relationStart r) (relationWord r)
    (relation_checked r).2.2.2.2.2.2.2.2.1

def basedRelation (r : RelationId) : Path (base (relationParent r)) (base (relationParent r)) :=
  path (relationParent r) true 0 0 (relationBasedWord r) (relation_checked r).2.2.2.2.2.2.2.2.2.2

end RauzyN4.Coloured.Common.ParentGraphs
