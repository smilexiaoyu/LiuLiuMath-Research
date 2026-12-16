import RauzyN4.ActualSurfaceOneRelation

/-! Apply the geometric producer to the SAME literal component of the
supplied completion boundary. No model surface or triangulation is input.
Completion existence is not asserted by this application. -/
noncomputable section
open Set Topology
open scoped ContinuousMap Manifold
open DifferentialGeometry.Topology
namespace RauzyN4.CompletionSurfaceOneRelation
open CompletionGluing CompletionBoundaryCharts CompletionBoundaryDecompositionGoal
open ActualCompletionBoundaryComponents SurfaceDiskGoal SurfaceDiskRelationGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem actual_component_based_quotient
    {X : Type} [TopologicalSpace X] (c : Completion X)
    (bc : BoundaryCharts halfInterior c) (i : ComponentIndex c)
    (b : ↥(componentSet c i)) :
    ∃ (d : ChartDisk ↥(componentSet c i)) (hb : b ∈ core d),
      ∃ q : Path (⟨b,hb⟩ : ↥(core d)) (boundaryLoop d 0),
        ∃ E : (FundamentalGroup ↥(core d) ⟨b,hb⟩ ⧸
            Subgroup.normalClosure {meridian d ⟨b,hb⟩ q}) ≃*
            FundamentalGroup ↥(componentSet c i) b,
          ∀ g, E (QuotientGroup.mk g) =
            FundamentalGroup.map (coreInclusion d) ⟨b,hb⟩ g := by
  letI := componentAtlas c bc i
  have h := component_surface c bc i
  letI := h.2.1
  letI := h.2.2.2
  exact ActualSurfaceOneRelation.original_based_quotient ↥(componentSet c i) b

/-- Every actual component and every point in it, without selecting a
convenient component and without assuming a free core group. -/
theorem actual_component_geometry_and_relation
    {X : Type} [TopologicalSpace X] (c : Completion X)
    (bc : BoundaryCharts halfInterior c) (i : ComponentIndex c)
    (b : ↥(componentSet c i)) :
    ∃ d : ChartDisk ↥(componentSet c i), b ∈ core d ∧
      IsCompact (core d) ∧ IsPathConnected (core d) ∧
      core d ∪ disk d = univ ∧ frontier (hole d) = rim d ∧ ExactDiskRelation d := by
  letI := componentAtlas c bc i
  have h := component_surface c bc i
  letI := h.2.1
  letI := h.2.2.2
  exact ActualSurfaceOneRelation.original_frozen_goal ↥(componentSet c i) b

end RauzyN4.CompletionSurfaceOneRelation
