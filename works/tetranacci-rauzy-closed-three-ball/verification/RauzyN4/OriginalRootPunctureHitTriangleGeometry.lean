import RauzyN4.OriginalRootPunctureHitGeometry

/-! Lift the three already chosen actual edge paths of a relation triangle into
one complete original coface envelope. The ternary join is simply connected and
avoids the deleted point. -/
noncomputable section
open Set Filter Topology Metric ContinuousMap
namespace RauzyN4.PunctureGeometry
open RauzyN4.Coloured.Common.OriginalLC1
open RauzyN4.DowkerOne
set_option maxHeartbeats 5000000

abbrev HitTriangleEnvelope {r : Fin 12} {x : rootContact r} {n : ℕ}
    (t : DowkerOne.Triangle (HitRelation r x n)) :=
  RootCovers.envelope r n (hitTriangleJoinRootLabel t)

def hitTrianglePointA {r : Fin 12} {x : rootContact r} {n : ℕ}
    (t : DowkerOne.Triangle (HitRelation r x n)) : HitTriangleEnvelope t :=
  ⟨(hitVertexAnchor t.a).val, hitTriangleAnchor_a_mem t⟩

def hitTrianglePointB {r : Fin 12} {x : rootContact r} {n : ℕ}
    (t : DowkerOne.Triangle (HitRelation r x n)) : HitTriangleEnvelope t :=
  ⟨(hitVertexAnchor t.b).val, hitTriangleAnchor_b_mem t⟩

def hitTrianglePointC {r : Fin 12} {x : rootContact r} {n : ℕ}
    (t : DowkerOne.Triangle (HitRelation r x n)) : HitTriangleEnvelope t :=
  ⟨(hitVertexAnchor t.c).val, hitTriangleAnchor_c_mem t⟩

def hitTriangleABPath {r : Fin 12} {x : rootContact r} {n : ℕ}
    (t : DowkerOne.Triangle (HitRelation r x n)) :
    Path (hitTrianglePointA t) (hitTrianglePointB t) where
  toFun u := ⟨hitEdgeRootPath (t.ab (HitRelation r x n)) u,
    hitTriangleABRootPath_mem t u⟩
  continuous_toFun := (hitEdgeRootPath (t.ab (HitRelation r x n))).continuous.subtype_mk _
  source' := Subtype.ext (hitEdgeRootPath (t.ab (HitRelation r x n))).source
  target' := Subtype.ext (hitEdgeRootPath (t.ab (HitRelation r x n))).target

def hitTriangleBCPath {r : Fin 12} {x : rootContact r} {n : ℕ}
    (t : DowkerOne.Triangle (HitRelation r x n)) :
    Path (hitTrianglePointB t) (hitTrianglePointC t) where
  toFun u := ⟨hitEdgeRootPath (t.bc (HitRelation r x n)) u,
    hitTriangleBCRootPath_mem t u⟩
  continuous_toFun := (hitEdgeRootPath (t.bc (HitRelation r x n))).continuous.subtype_mk _
  source' := Subtype.ext (hitEdgeRootPath (t.bc (HitRelation r x n))).source
  target' := Subtype.ext (hitEdgeRootPath (t.bc (HitRelation r x n))).target

def hitTriangleACPath {r : Fin 12} {x : rootContact r} {n : ℕ}
    (t : DowkerOne.Triangle (HitRelation r x n)) :
    Path (hitTrianglePointA t) (hitTrianglePointC t) where
  toFun u := ⟨hitEdgeRootPath (t.ac (HitRelation r x n)) u,
    hitTriangleACRootPath_mem t u⟩
  continuous_toFun := (hitEdgeRootPath (t.ac (HitRelation r x n))).continuous.subtype_mk _
  source' := Subtype.ext (hitEdgeRootPath (t.ac (HitRelation r x n))).source
  target' := Subtype.ext (hitEdgeRootPath (t.ac (HitRelation r x n))).target


def hitTriangleEnvelopeToPuncture {r : Fin 12} {x : rootContact r} {n : ℕ}
    (t : DowkerOne.Triangle (HitRelation r x n)) :
    C(HitTriangleEnvelope t, Puncture r x) where
  toFun z := ⟨z.val, by
    intro h
    let E : Set (rootContact r) :=
      RootCovers.envelope r n (hitTriangleJoinRootLabel t)
    have hzE : z.val ∈ E := z.property
    have hxE : x ∈ E := h ▸ hzE
    exact (hitTriangleJoinLabel t).property hxE⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

@[simp] theorem hitTriangleEnvelopeToPuncture_val
    {r : Fin 12} {x : rootContact r} {n : ℕ}
    (t : DowkerOne.Triangle (HitRelation r x n)) (z : HitTriangleEnvelope t) :
    (hitTriangleEnvelopeToPuncture t z).val = z.val := rfl

theorem hitTriangleABPath_map {r : Fin 12} {x : rootContact r} {n : ℕ}
    (t : DowkerOne.Triangle (HitRelation r x n)) :
    (hitTriangleABPath t).map (hitTriangleEnvelopeToPuncture t).continuous =
      hitEdgePath (t.ab (HitRelation r x n)) := by
  apply Path.ext
  funext u
  apply Subtype.ext
  rfl

theorem hitTriangleBCPath_map {r : Fin 12} {x : rootContact r} {n : ℕ}
    (t : DowkerOne.Triangle (HitRelation r x n)) :
    (hitTriangleBCPath t).map (hitTriangleEnvelopeToPuncture t).continuous =
      hitEdgePath (t.bc (HitRelation r x n)) := by
  apply Path.ext
  funext u
  apply Subtype.ext
  rfl

theorem hitTriangleACPath_map {r : Fin 12} {x : rootContact r} {n : ℕ}
    (t : DowkerOne.Triangle (HitRelation r x n)) :
    (hitTriangleACPath t).map (hitTriangleEnvelopeToPuncture t).continuous =
      hitEdgePath (t.ac (HitRelation r x n)) := by
  apply Path.ext
  funext u
  apply Subtype.ext
  rfl

theorem hitTriangleEnvelope_simplyConnected
    {r : Fin 12} {x : rootContact r} {n : ℕ}
    (t : DowkerOne.Triangle (HitRelation r x n)) :
    SimplyConnectedSpace (HitTriangleEnvelope t) :=
  RootNeighborhoods.envelope_simplyConnected r n (hitTriangleJoinRootLabel t)

end RauzyN4.PunctureGeometry
