import RauzyN4.R148ActualRegionalRead
import RauzyN4.BingActualCanonicalGoal

/-! The original fixed Reference, the canonical Geometry for every stopping
depth and the literal closed-three-ball proposition. -/
noncomputable section
open Set Topology
namespace RauzyN4.R148LiteralClosedBallFromReference
open PlanarOriginalFixedReference R148AdaptivePlanarRead R148ActualScheduledRegions
open R148ActualGenuineFaceReader R148ActualFiniteSurfaceNames
open R148AdaptiveFiniteGeometry R148AdaptiveCanonicalTransport
open BingActualInitialPLRealization BingPhysicalColouredTileTransport
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

def reference (d : ℕ) : Reference where
  A := PlanarOriginalFixedReference.A d
  charts := (schedule d).charts
  square := (schedule d).square
  placement := position d
  continuous := (schedule d).continuous
  labels := kept d
  startLevel := 27
  target := (schedule d).target
  start := (schedule d).start
  read := R148ActualRegionalRead.read d

theorem genuine_faces (d : ℕ) : ReadsGenuineWallFaces ambientInitial d (reference d) := by
  intro N
  obtain ⟨M,late,all⟩ := fixed_genuine_faces d N
  refine ⟨M,late,?_⟩
  intro v n hn a b f ha hb ea eb atEdge hit
  obtain ⟨j,hj,w,eq⟩ := all v n hn a b f ha hb ea eb atEdge hit
  exact ⟨j,hj,w,eq.symm.subset⟩

/-- A value of the original Geometry structure whose reference is
definitionally the fixed reference constructed above. -/
def canonicalGeometry (d : ℕ) : Geometry ambientInitial (canonical ambientInitial d) :=
  R148ActualCanonicalGeometry.from_named_patch ambientInitial_advances sourceGeometry targetGeometry
    source_cells d (reference d)
    (patch_of_finite_labels ambientInitial_advances source_cells d (reference d) (position d)
      (fun _ _ => rfl) (original_carrier d) (required_subset_kept d))
    (genuine_faces d)

theorem canonicalGeometry_reference (d : ℕ) : (canonicalGeometry d).reference=reference d := rfl

/-- The published finite-surface interface, applied to that same reference. -/
theorem canonicalTables : ∀ d : ℕ, Nonempty (Geometry ambientInitial (canonical ambientInitial d)) :=
  actual_geometry_family (fun d => ⟨(canonicalGeometry d).reference,position d,fun _ _ => rfl,
    original_carrier d,required_subset_kept d,genuine_faces d⟩)

theorem closedThreeBall : Goals.ClosedThreeBall :=
  BingActualCanonicalGoal.closed_three_ball_of_actual_canonical_tables canonicalTables

end RauzyN4.R148LiteralClosedBallFromReference
