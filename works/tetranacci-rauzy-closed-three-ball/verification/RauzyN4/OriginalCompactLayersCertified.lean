import RauzyN4.OriginalLayerExhaustion
import RauzyN4.FrozenOriginalCompactLayerGoal

/-! Unconditional original compact THREE-MANIFOLD interlayers and their
exact chain interfaces. No product structure, stable genus, new terminal
compactification, or later-boundary inner injection is claimed. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalCompactLayersCertified
open SphericalCoreDomains R148ActualSphereCompactification
open OriginalPLSurfaceCore OriginalComplementComponents OriginalSurfaceCoreExhaustion
open OriginalIncompressibleEndSurfaces OriginalCompactLayer OriginalLayerMaps
open OriginalLayerExhaustion OriginalCompactLayerGoal
set_option autoImplicit false
set_option Elab.async false
local instance : DecidableEq R3Coordinates := Classical.decEq _
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- Exact old-object signatures with no supplied collar, triangulation or
manifold structure on the interlayer. These are all outputs. -/
theorem original_frozen_compact_layer_goal : FrozenOriginalCompactLayers := by
  intro O hO p hp m n hmn i
  obtain ⟨R,hRf,hRm,hRc,hR,hbd⟩:=all_original_compact_PL_layers O hO p hp m n hmn i
  have hnest:=strict_nested O hO p hp hmn
  refine ⟨R,hRf,hRm,hRc,hR,hbd,isCompact_carrier _ _ i,carrier_inside_original _ _ i,
    carrier_frontier _ _ hnest i,earlier_surface_subset _ _ hnest i,?_⟩
  intro x
  exact earlier_inclusion_pi1_injective _ _ hp hnest i x

theorem exact_three_stage_gluing (O:Set SphereThree) (hO:ControlledDomain O)
    (p:SphereThree) (hp:p∉O) (m n k:ℕ) (hmn:m<n) (hnk:n<k) (i:Index O) :
    rawLayer O hO p hp m k i=rawLayer O hO p hp m n i∪rawLayer O hO p hp n k i ∧
      rawLayer O hO p hp m n i∩rawLayer O hO p hp n k i=surface (sequence O hO p hp n) i :=
  ⟨OriginalLayerExhaustion.layer_union O hO p hp m n k hmn hnk i,
    OriginalLayerExhaustion.layer_overlap O hO p hp m n k hmn hnk i⟩

theorem original_closed_branch_is_union_of_compact_layers
    (O:Set SphereThree) (hO:ControlledDomain O) (p:SphereThree) (hp:p∉O) (m:ℕ) (i:Index O) :
    (⋃n:ℕ,⋃(_ : m<n),rawLayer O hO p hp m n i)=closedEndBranch (sequence O hO p hp m) i :=
  union_all_layers O hO p hp m i

theorem every_compact_in_original_branch_captured
    (O:Set SphereThree) (hO:ControlledDomain O) (p:SphereThree) (hp:p∉O) (m:ℕ) (i:Index O)
    (K:Set SphereThree) (hK:IsCompact K) (hKB:K⊆closedEndBranch (sequence O hO p hp m) i) :
    ∃n:ℕ,m<n ∧ K⊆rawLayer O hO p hp m n i := compact_capture O hO p hp m i K hK hKB

/-- The same literal spherical image of each original n4 component
consumes all interlayers. No replacement domain or chosen end is supplied. -/
theorem actual_n4_component_layers
    (q:ℕ) (A:Finset GlobalPairEmbedding.GCell) (hA:∀c∈A,GlobalPairEmbedding.GlobalStops q c)
    (x:stablePlane) (hx:x∈interior (GlobalSafeRemainder.carrier A)) :
    let O:=planeToSphere '' pathComponentIn (interior (GlobalSafeRemainder.carrier A)) x
    let hO:=actual_component_controlled q A hA x hx
    ∃hp:infinity∉O,∀m n:ℕ,m<n → ∀i:Index O,
      ∃R:Geometry.SimplicialComplex ℝ R3Coordinates,R.faces.Finite ∧
        IsCombinatorialManifoldWithBoundary 3 R ∧ IsConnected R.space ∧
        coordinateChart infinity '' R.space=rawLayer O hO infinity hp m n i ∧
        coordinateChart infinity '' (boundaryComplex 3 R).space=
          surface (sequence O hO infinity hp m) i∪surface (sequence O hO infinity hp n) i := by
  let O:=planeToSphere '' pathComponentIn (interior (GlobalSafeRemainder.carrier A)) x
  let hO:=actual_component_controlled q A hA x hx
  have hp:infinity∉O:=by
    rintro ⟨y,hy,he⟩
    exact planeToSphere_ne_infinity y he
  exact ⟨hp,fun m n hmn i=>all_original_compact_PL_layers O hO infinity hp m n hmn i⟩

end RauzyN4.OriginalCompactLayersCertified
