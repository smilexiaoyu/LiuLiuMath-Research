import RauzyN4.OriginalRootPunctureDowkerH1
import RauzyN4.OriginalRootSimplyConnectedNeighborhoods

/-! Actual points and paths realizing the dual realized-hit relation inside the
unchanged punctured original root. Binary and ternary unions of realized exact
hit labels are positive cofaces because a common upper label supplies one true
common original point. No arbitrary union of open-label indices is asserted to
be positive. -/
noncomputable section
open Set Filter Topology Metric
namespace RauzyN4.PunctureGeometry
open RauzyN4.Coloured.Common.OriginalLC1
open RauzyN4.DowkerOne
set_option maxHeartbeats 5000000

abbrev HitRelation (r : Fin 12) (x : rootContact r) (n : ℕ) :=
  DowkerOne.transpose (avoidingHitRelation r x n)
abbrev HitVertex (r : Fin 12) (x : rootContact r) (n : ℕ) :=
  DowkerOne.Vertex (HitRelation r x n)

def hitVertexAnchor {r : Fin 12} {x : rootContact r} {n : ℕ}
    (a : HitVertex r x n) : Puncture r x :=
  Classical.choose (realizedHitLabel_has_witness a.val)

theorem hitVertexAnchor_exact {r : Fin 12} {x : rootContact r} {n : ℕ}
    (a : HitVertex r x n) :
    a.val.val.val = exactHitLabel r n (hitVertexAnchor a).val :=
  Classical.choose_spec (realizedHitLabel_has_witness a.val)

theorem hitVertexAnchor_open {r : Fin 12} {x : rootContact r} {n : ℕ}
    (a : HitVertex r x n) :
    hitVertexAnchor a ∈ punctureOpenLabel r x n a.val.val := by
  change (hitVertexAnchor a).val ∈ RootCovers.openLabel r n a.val.val
  rw [hitVertexAnchor_exact a]
  exact exactHitLabel_open r n (hitVertexAnchor a).val

theorem hitVertexAnchor_envelope {r : Fin 12} {x : rootContact r} {n : ℕ}
    (a : HitVertex r x n) :
    hitVertexAnchor a ∈ punctureEnvelope r x n a.val.val :=
  punctureOpenLabel_subset_envelope r x n a.val.val (hitVertexAnchor_open a)


def hitEdgeUpper {r : Fin 12} {x : rootContact r} {n : ℕ}
    (e : DowkerOne.Edge (HitRelation r x n)) : AvoidingLabel r x n :=
  Classical.choose e.common

theorem hitEdgeUpper_spec {r : Fin 12} {x : rootContact r} {n : ℕ}
    (e : DowkerOne.Edge (HitRelation r x n)) :
    HitBelow e.a.val (hitEdgeUpper e) ∧ HitBelow e.b.val (hitEdgeUpper e) :=
  Classical.choose_spec e.common

def hitEdgeJoinRootLabel {r : Fin 12} {x : rootContact r} {n : ℕ}
    (e : DowkerOne.Edge (HitRelation r x n)) : RootCovers.Label r n := by
  let U := hitEdgeUpper e
  let z := Classical.choose U.val.property.2
  have hz := Classical.choose_spec U.val.property.2
  refine ⟨e.a.val.val.val.val ∪ e.b.val.val.val.val, ?_, z, ?_⟩
  · exact e.a.val.val.val.property.1.mono Finset.subset_union_left
  · intro c hc
    rcases Finset.mem_union.mp hc with ha | hb
    · exact hz c ((hitEdgeUpper_spec e).1 ha)
    · exact hz c ((hitEdgeUpper_spec e).2 hb)

theorem hitEdgeJoin_subset_upper {r : Fin 12} {x : rootContact r} {n : ℕ}
    (e : DowkerOne.Edge (HitRelation r x n)) :
    (hitEdgeJoinRootLabel e).val ⊆ (hitEdgeUpper e).val.val := by
  intro c hc
  rcases Finset.mem_union.mp hc with ha | hb
  · exact (hitEdgeUpper_spec e).1 ha
  · exact (hitEdgeUpper_spec e).2 hb

def hitEdgeJoinLabel {r : Fin 12} {x : rootContact r} {n : ℕ}
    (e : DowkerOne.Edge (HitRelation r x n)) : AvoidingLabel r x n :=
  ⟨hitEdgeJoinRootLabel e, by
    intro hx
    exact (hitEdgeUpper e).property
      (envelope_mono (hitEdgeJoin_subset_upper e) hx)⟩

theorem hitEdgeJoin_left_subset {r : Fin 12} {x : rootContact r} {n : ℕ}
    (e : DowkerOne.Edge (HitRelation r x n)) :
    e.a.val.val.val.val ⊆ (hitEdgeJoinRootLabel e).val :=
  Finset.subset_union_left

theorem hitEdgeJoin_right_subset {r : Fin 12} {x : rootContact r} {n : ℕ}
    (e : DowkerOne.Edge (HitRelation r x n)) :
    e.b.val.val.val.val ⊆ (hitEdgeJoinRootLabel e).val :=
  Finset.subset_union_right


theorem hitEdgeAnchor_left_mem {r : Fin 12} {x : rootContact r} {n : ℕ}
    (e : DowkerOne.Edge (HitRelation r x n)) :
    (hitVertexAnchor e.a).val ∈ RootCovers.envelope r n (hitEdgeJoinRootLabel e) :=
  envelope_mono (hitEdgeJoin_left_subset e) (hitVertexAnchor_envelope e.a)

theorem hitEdgeAnchor_right_mem {r : Fin 12} {x : rootContact r} {n : ℕ}
    (e : DowkerOne.Edge (HitRelation r x n)) :
    (hitVertexAnchor e.b).val ∈ RootCovers.envelope r n (hitEdgeJoinRootLabel e) :=
  envelope_mono (hitEdgeJoin_right_subset e) (hitVertexAnchor_envelope e.b)

def hitEdgeJoinedRoot {r : Fin 12} {x : rootContact r} {n : ℕ}
    (e : DowkerOne.Edge (HitRelation r x n)) :
    JoinedIn (RootCovers.envelope r n (hitEdgeJoinRootLabel e))
      (hitVertexAnchor e.a).val (hitVertexAnchor e.b).val :=
  (RootNeighborhoods.envelope_simplyConnected r n (hitEdgeJoinRootLabel e)).isPathConnected.joinedIn
    (hitVertexAnchor e.a).val (hitEdgeAnchor_left_mem e)
    (hitVertexAnchor e.b).val (hitEdgeAnchor_right_mem e)

def hitEdgeRootPath {r : Fin 12} {x : rootContact r} {n : ℕ}
    (e : DowkerOne.Edge (HitRelation r x n)) :
    Path (hitVertexAnchor e.a).val (hitVertexAnchor e.b).val :=
  (hitEdgeJoinedRoot e).somePath

theorem hitEdgeRootPath_mem {r : Fin 12} {x : rootContact r} {n : ℕ}
    (e : DowkerOne.Edge (HitRelation r x n)) (t : unitInterval) :
    hitEdgeRootPath e t ∈ RootCovers.envelope r n (hitEdgeJoinRootLabel e) :=
  (hitEdgeJoinedRoot e).somePath_mem t

def hitEdgePath {r : Fin 12} {x : rootContact r} {n : ℕ}
    (e : DowkerOne.Edge (HitRelation r x n)) :
    Path (hitVertexAnchor e.a) (hitVertexAnchor e.b) where
  toFun t := ⟨hitEdgeRootPath e t, by
    intro h
    let E : Set (rootContact r) :=
      RootCovers.envelope r n (hitEdgeJoinRootLabel e)
    have hm : hitEdgeRootPath e t ∈ E := hitEdgeRootPath_mem e t
    have hxE : x ∈ E := h ▸ hm
    exact (hitEdgeJoinLabel e).property hxE⟩
  continuous_toFun := (hitEdgeRootPath e).continuous.subtype_mk _
  source' := Subtype.ext (hitEdgeRootPath e).source
  target' := Subtype.ext (hitEdgeRootPath e).target

@[simp] theorem hitEdgePath_val {r : Fin 12} {x : rootContact r} {n : ℕ}
    (e : DowkerOne.Edge (HitRelation r x n)) (t : unitInterval) :
    (hitEdgePath e t).val = hitEdgeRootPath e t := rfl

theorem hitEdgePath_mem_join {r : Fin 12} {x : rootContact r} {n : ℕ}
    (e : DowkerOne.Edge (HitRelation r x n)) (t : unitInterval) :
    hitEdgePath e t ∈ punctureEnvelope r x n (hitEdgeJoinRootLabel e) :=
  hitEdgeRootPath_mem e t


def hitTriangleUpper {r : Fin 12} {x : rootContact r} {n : ℕ}
    (t : DowkerOne.Triangle (HitRelation r x n)) : AvoidingLabel r x n :=
  Classical.choose t.common

theorem hitTriangleUpper_spec {r : Fin 12} {x : rootContact r} {n : ℕ}
    (t : DowkerOne.Triangle (HitRelation r x n)) :
    HitBelow t.a.val (hitTriangleUpper t) ∧
    HitBelow t.b.val (hitTriangleUpper t) ∧
    HitBelow t.c.val (hitTriangleUpper t) :=
  Classical.choose_spec t.common

def hitTriangleJoinRootLabel {r : Fin 12} {x : rootContact r} {n : ℕ}
    (t : DowkerOne.Triangle (HitRelation r x n)) : RootCovers.Label r n := by
  let U := hitTriangleUpper t
  let z := Classical.choose U.val.property.2
  have hz := Classical.choose_spec U.val.property.2
  refine ⟨(t.a.val.val.val.val ∪ t.b.val.val.val.val) ∪ t.c.val.val.val.val,
    ?_, z, ?_⟩
  · exact (t.a.val.val.val.property.1.mono Finset.subset_union_left).mono
      Finset.subset_union_left
  · intro d hd
    rcases Finset.mem_union.mp hd with hab | hc
    · rcases Finset.mem_union.mp hab with ha | hb
      · exact hz d ((hitTriangleUpper_spec t).1 ha)
      · exact hz d ((hitTriangleUpper_spec t).2.1 hb)
    · exact hz d ((hitTriangleUpper_spec t).2.2 hc)

theorem hitTriangleJoin_subset_upper {r : Fin 12} {x : rootContact r} {n : ℕ}
    (t : DowkerOne.Triangle (HitRelation r x n)) :
    (hitTriangleJoinRootLabel t).val ⊆ (hitTriangleUpper t).val.val := by
  intro d hd
  rcases Finset.mem_union.mp hd with hab | hc
  · rcases Finset.mem_union.mp hab with ha | hb
    · exact (hitTriangleUpper_spec t).1 ha
    · exact (hitTriangleUpper_spec t).2.1 hb
  · exact (hitTriangleUpper_spec t).2.2 hc

def hitTriangleJoinLabel {r : Fin 12} {x : rootContact r} {n : ℕ}
    (t : DowkerOne.Triangle (HitRelation r x n)) : AvoidingLabel r x n :=
  ⟨hitTriangleJoinRootLabel t, by
    intro hx
    exact (hitTriangleUpper t).property
      (envelope_mono (hitTriangleJoin_subset_upper t) hx)⟩

theorem hitTriangleJoin_a_subset {r : Fin 12} {x : rootContact r} {n : ℕ}
    (t : DowkerOne.Triangle (HitRelation r x n)) :
    t.a.val.val.val.val ⊆ (hitTriangleJoinRootLabel t).val := by
  intro d hd
  exact Finset.mem_union_left _ (Finset.mem_union_left _ hd)

theorem hitTriangleJoin_b_subset {r : Fin 12} {x : rootContact r} {n : ℕ}
    (t : DowkerOne.Triangle (HitRelation r x n)) :
    t.b.val.val.val.val ⊆ (hitTriangleJoinRootLabel t).val := by
  intro d hd
  exact Finset.mem_union_left _ (Finset.mem_union_right _ hd)

theorem hitTriangleJoin_c_subset {r : Fin 12} {x : rootContact r} {n : ℕ}
    (t : DowkerOne.Triangle (HitRelation r x n)) :
    t.c.val.val.val.val ⊆ (hitTriangleJoinRootLabel t).val := by
  intro d hd
  exact Finset.mem_union_right _ hd


theorem hitEdgeABJoin_subset_triangle {r : Fin 12} {x : rootContact r} {n : ℕ}
    (t : DowkerOne.Triangle (HitRelation r x n)) :
    (hitEdgeJoinRootLabel (t.ab (HitRelation r x n))).val ⊆
      (hitTriangleJoinRootLabel t).val := by
  intro d hd
  rcases Finset.mem_union.mp hd with ha | hb
  · exact hitTriangleJoin_a_subset t ha
  · exact hitTriangleJoin_b_subset t hb

theorem hitEdgeBCJoin_subset_triangle {r : Fin 12} {x : rootContact r} {n : ℕ}
    (t : DowkerOne.Triangle (HitRelation r x n)) :
    (hitEdgeJoinRootLabel (t.bc (HitRelation r x n))).val ⊆
      (hitTriangleJoinRootLabel t).val := by
  intro d hd
  rcases Finset.mem_union.mp hd with hb | hc
  · exact hitTriangleJoin_b_subset t hb
  · exact hitTriangleJoin_c_subset t hc

theorem hitEdgeACJoin_subset_triangle {r : Fin 12} {x : rootContact r} {n : ℕ}
    (t : DowkerOne.Triangle (HitRelation r x n)) :
    (hitEdgeJoinRootLabel (t.ac (HitRelation r x n))).val ⊆
      (hitTriangleJoinRootLabel t).val := by
  intro d hd
  rcases Finset.mem_union.mp hd with ha | hc
  · exact hitTriangleJoin_a_subset t ha
  · exact hitTriangleJoin_c_subset t hc

theorem hitTriangleAnchor_a_mem {r : Fin 12} {x : rootContact r} {n : ℕ}
    (t : DowkerOne.Triangle (HitRelation r x n)) :
    (hitVertexAnchor t.a).val ∈ RootCovers.envelope r n (hitTriangleJoinRootLabel t) :=
  envelope_mono (hitTriangleJoin_a_subset t) (hitVertexAnchor_envelope t.a)

theorem hitTriangleAnchor_b_mem {r : Fin 12} {x : rootContact r} {n : ℕ}
    (t : DowkerOne.Triangle (HitRelation r x n)) :
    (hitVertexAnchor t.b).val ∈ RootCovers.envelope r n (hitTriangleJoinRootLabel t) :=
  envelope_mono (hitTriangleJoin_b_subset t) (hitVertexAnchor_envelope t.b)

theorem hitTriangleAnchor_c_mem {r : Fin 12} {x : rootContact r} {n : ℕ}
    (t : DowkerOne.Triangle (HitRelation r x n)) :
    (hitVertexAnchor t.c).val ∈ RootCovers.envelope r n (hitTriangleJoinRootLabel t) :=
  envelope_mono (hitTriangleJoin_c_subset t) (hitVertexAnchor_envelope t.c)

theorem hitTriangleABRootPath_mem {r : Fin 12} {x : rootContact r} {n : ℕ}
    (t : DowkerOne.Triangle (HitRelation r x n)) (u : unitInterval) :
    hitEdgeRootPath (t.ab (HitRelation r x n)) u ∈
      RootCovers.envelope r n (hitTriangleJoinRootLabel t) :=
  envelope_mono (hitEdgeABJoin_subset_triangle t)
    (hitEdgeRootPath_mem (t.ab (HitRelation r x n)) u)

theorem hitTriangleBCRootPath_mem {r : Fin 12} {x : rootContact r} {n : ℕ}
    (t : DowkerOne.Triangle (HitRelation r x n)) (u : unitInterval) :
    hitEdgeRootPath (t.bc (HitRelation r x n)) u ∈
      RootCovers.envelope r n (hitTriangleJoinRootLabel t) :=
  envelope_mono (hitEdgeBCJoin_subset_triangle t)
    (hitEdgeRootPath_mem (t.bc (HitRelation r x n)) u)

theorem hitTriangleACRootPath_mem {r : Fin 12} {x : rootContact r} {n : ℕ}
    (t : DowkerOne.Triangle (HitRelation r x n)) (u : unitInterval) :
    hitEdgeRootPath (t.ac (HitRelation r x n)) u ∈
      RootCovers.envelope r n (hitTriangleJoinRootLabel t) :=
  envelope_mono (hitEdgeACJoin_subset_triangle t)
    (hitEdgeRootPath_mem (t.ac (HitRelation r x n)) u)

end RauzyN4.PunctureGeometry
