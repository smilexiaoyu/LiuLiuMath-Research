import RauzyN4.FillingGraphData
import RauzyN4.PathWordGroups

/-! All 341 physical edge keys have one original parametrized path. Each of
76 graph occurrences is proved to live in its specified original carrier.
Coincident or crossing edges are allowed; no graph embedding is assumed. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common.FillingGeometry
open Data OccurrenceData FillingData
set_option maxHeartbeats 4000000

abbrev I := unitInterval

def arcValue (a : ArcData.ArcId) (t : I) : R4 := (ArcGeometry.originalArcHomeomorph a t:R4)

theorem arcValue_continuous (a : ArcData.ArcId) : Continuous (arcValue a) :=
  continuous_subtype_val.comp (ArcGeometry.originalArcHomeomorph a).continuous

theorem arcValue_endpoint (a : ArcData.ArcId) (k : Fin 2) :
    arcValue a (VariableZipper.endParam k)=Kernel.rationalPoint (ArcData.endpoint a k) :=
  ArcGeometry.originalArcHomeomorph_endpoints a k

def physicalValue (e : PhysicalId) (t : I) : R4 :=
  proj (physicalShift e)+(if physicalScaled e then H (arcValue (physicalArc e) t) else arcValue (physicalArc e) t)

theorem physicalValue_continuous (e : PhysicalId) : Continuous (physicalValue e) := by
  unfold physicalValue
  cases h : physicalScaled e
  · simp only [h,Bool.false_eq_true,ite_false]
    exact continuous_const.add (arcValue_continuous _)
  · simp only [h,ite_true]
    exact continuous_const.add (continuous_H.comp (arcValue_continuous _))

theorem physicalValue_endpoint (e : PhysicalId) (k : Fin 2) :
    physicalValue e (VariableZipper.endParam k)=Kernel.rationalPoint (physicalEndpoint e k) := by
  unfold physicalValue physicalEndpoint
  rw [arcValue_endpoint]
  cases h : physicalScaled e
  · simp only [h,Bool.false_eq_true,ite_false]
    exact (Occurrences.rationalPoint_translate _ _).symm
  · simp only [h,ite_true]
    exact (rationalPoint_affine rfl).symm

def physicalPath (e : PhysicalId) : Path (Kernel.rationalPoint (physicalEndpoint e 0))
    (Kernel.rationalPoint (physicalEndpoint e 1)) where
  toFun := physicalValue e
  continuous_toFun := physicalValue_continuous e
  source' := physicalValue_endpoint e 0
  target' := physicalValue_endpoint e 1

def K (g : GraphId) : Set R4 := contact (parentId (graphParent g))

/-- The SAME physical parameter is retained under the actual child affine
map. This identity, not just equality of images, binds every assembly edge. -/
theorem value_binding (g : GraphId) (e : EdgeSlot) (t : I) :
    physicalValue (edgeId g e) t=
      if graphAssembly g then stepMap (originRow g e) (Occurrences.actualPath (origin g e) t)
      else Occurrences.actualPath (origin g e) t := by
  have h := (geometry_checked g).1 e
  cases hg : graphAssembly g
  · simp only [hg,Bool.false_eq_true,ite_false] at h ⊢
    simp only [physicalValue,h.1,h.2.1,h.2.2.1,Bool.false_eq_true,ite_false]
    rfl
  · simp only [hg,ite_true] at h ⊢
    simp only [physicalValue,h.1,h.2.1,h.2.2.1,ite_true,proj_add,proj_integerM]
    change H (proj (rowShift (originRow g e)))+H (proj (shift (origin g e)))+
      H (arcValue (arc (origin g e)) t)=_
    change _=proj (integerM (rowShift (originRow g e)))+
      H (proj (shift (origin g e))+arcValue (arc (origin g e)) t)
    rw [proj_integerM,H_add,add_assoc]

theorem edge_in_carrier (g : GraphId) (e : EdgeSlot) (t : I) :
    physicalValue (edgeId g e) t ∈ K g := by
  rw [value_binding]
  have h := (geometry_checked g).1 e
  cases hg : graphAssembly g
  · simp only [hg,Bool.false_eq_true,ite_false] at h ⊢
    have hm := Occurrences.actualPath_in_parent (origin g e) t
    rwa [h.2.2.2] at hm
  · simp only [hg,ite_true] at h ⊢
    change _ ∈ contact (parentId (graphParent g))
    rw [contact_graph]
    refine mem_iUnion₂.mpr ⟨originRow g e,h.2.2.2.1,Occurrences.actualPath (origin g e) t,?_,rfl⟩
    rw [h.2.2.2.2]
    exact Occurrences.actualPath_in_parent _ _

def vertex (g : GraphId) (v : VertexId) : R4 := Kernel.rationalPoint (vertexNum g v)

theorem vertex_in_carrier (g : GraphId) (v : VertexId) : vertex g v ∈ K g := by
  have h := edge_in_carrier g (vertexEdge g v) (VariableZipper.endParam (vertexSide g v))
  rw [physicalValue_endpoint,← (geometry_checked g).2.2 v] at h
  exact h

def edgePath (g : GraphId) (e : EdgeSlot) : Path (vertex g (source g e)) (vertex g (target g e)) :=
  (physicalPath (edgeId g e)).cast
    (congrArg Kernel.rationalPoint ((geometry_checked g).2.1 e).1)
    (congrArg Kernel.rationalPoint ((geometry_checked g).2.1 e).2)

def graph (g : GraphId) : PathWords.Graph VertexId EdgeSlot (K g) where
  point v := ⟨vertex g v,vertex_in_carrier g v⟩
  source := source g
  target := target g
  edge e := {
    toFun := fun t => ⟨edgePath g e t,edge_in_carrier g e t⟩
    continuous_toFun := (edgePath g e).continuous.subtype_mk _
    source' := Subtype.ext (edgePath g e).source
    target' := Subtype.ext (edgePath g e).target }

theorem checked_binding (g : GraphId) (v z : VertexId) (w : EdgeWord) :
    PathWords.checked (graph g) v z w=walkChecked g v z w := by
  have hf : ∀ v w,PathWords.finish (graph g) v w=FillingData.finish g v w := by
    intro v w
    induction w generalizing v with
    | nil => rfl
    | cons a w ih => exact ih _
  have hv : ∀ v w,PathWords.valid (graph g) v w=FillingData.valid g v w := by
    intro v w
    induction w generalizing v with
    | nil => rfl
    | cons a w ih =>
      change (decide (v=PathWords.start (graph g) a) && PathWords.valid (graph g) (PathWords.stop (graph g) a) w)=_
      rw [ih]
      rfl
  unfold PathWords.checked walkChecked
  rw [hf,hv]

def path (g : GraphId) (v z : VertexId) (w : EdgeWord) (h : walkChecked g v z w=true) :
    Path ((graph g).point v) ((graph g).point z) :=
  PathWords.path (graph g) v z w (by rwa [checked_binding])

def stem (g : GraphId) (v : VertexId) : Path ((graph g).point 0) ((graph g).point v) :=
  (path g 0 (stemTarget g v) (stemWord g v) ((tree_checked g).1 v).1).cast rfl
    (Subtype.ext (congrArg Kernel.rationalPoint ((tree_checked g).1 v).2)).symm

/-- Every accepted graph word is already an original-carrier-valued path. -/
theorem all_graph_words_original (g : GraphId) (v z : VertexId) (w : EdgeWord)
    (h : walkChecked g v z w=true) :
    ∃ p : Path (vertex g v) (vertex g z),∀ t,p t ∈ K g :=
  ⟨(path g v z w h).map continuous_subtype_val,fun t => (path g v z w h t).property⟩

end RauzyN4.Coloured.Common.FillingGeometry
