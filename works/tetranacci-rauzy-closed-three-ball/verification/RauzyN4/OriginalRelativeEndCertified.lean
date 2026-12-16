import RauzyN4.RelativeProtectedCost
import RauzyN4.OriginalRelativeLayerReduction

/-! Actual relative geometry attached to the original captured end layers.
The caller supplies only the already-defined original controlled domain.
Neither a protected surface, a disk, a trace nor a generating map is input. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalRelativeEndCertified
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalCompactLayer OriginalLayerPolyhedron
open OriginalLayerMaps OriginalIncompressibleEndSurfaces OriginalRelativeLayerSource
open OriginalLayerExhaustion OriginalEndLayerGenerators
open MixedCoreGoal RelativeInnerCoreGoal RelativeInnerPresentation OriginalRelativeLayerReduction
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
local instance : DecidableEq R3Coordinates:=Classical.decEq _

theorem original_open_relative_frozen_goal : FrozenRelativeInnerCore (E:=R3Coordinates) :=
  RelativeInnerTermination.original_frozen_goal

theorem original_closed_relative_frozen_goal :
    ClosedCarrierRelativeGoal.FrozenClosedCarrierRelativeInnerCore (E:=R3Coordinates) :=
  OriginalRelativeLayerSource.closed_carrier_frozen_goal

theorem actual_uniform_original_relative_reduction
    (O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O)(m:ℕ) :
    ∃n:ℕ,m<n ∧ ∀k:ℕ,n≤k → ∀i:Index O,
      ∀b:coordinateCarrier (core O hO p hp m) (core O hO p hp k) i,
      ∃d:Reduction (core O hO p hp m) (core O hO p hp k) i b,
        Subgroup.closure ((FundamentalGroup.map
          (toOriginalBranch (core O hO p hp m) (core O hO p hp k) i) b) ''
          generators d.data.terminal b d.data.anchors d.data.connectors d.data.loops)=⊤ := by
  obtain ⟨n,hmn,hn⟩:=all_ends_uniform_capture O hO p hp m
  refine ⟨n,hmn,?_⟩
  intro k hnk i b
  have hmk:m<k:=lt_of_lt_of_le hmn hnk
  obtain ⟨d⟩:=OriginalRelativeLayerReduction.produce (core O hO p hp m) (core O hO p hp k)
    hp (strict_nested O hO p hp hmk) i b
  exact ⟨d,original_end_ordinary_generation _ _ hp i (hn k hnk i) b d⟩

theorem actual_n4_component_relative_reduction
    (q:ℕ)(A:Finset GlobalPairEmbedding.GCell)(hA:∀c∈A,GlobalPairEmbedding.GlobalStops q c)
    (x:stablePlane)(hx:x∈interior (GlobalSafeRemainder.carrier A))(p:SphereThree)
    (hp:p∉R148ActualSphereCompactification.planeToSphere ''
      pathComponentIn (interior (GlobalSafeRemainder.carrier A)) x)(m:ℕ) :
    let O:=R148ActualSphereCompactification.planeToSphere ''
      pathComponentIn (interior (GlobalSafeRemainder.carrier A)) x
    let hO:=actual_component_controlled q A hA x hx
    ∃n:ℕ,m<n ∧ ∀k:ℕ,n≤k → ∀i:Index O,
      ∀b:coordinateCarrier (core O hO p hp m) (core O hO p hp k) i,
      ∃d:Reduction (core O hO p hp m) (core O hO p hp k) i b,
        Subgroup.closure ((FundamentalGroup.map
          (toOriginalBranch (core O hO p hp m) (core O hO p hp k) i) b) ''
          generators d.data.terminal b d.data.anchors d.data.connectors d.data.loops)=⊤ := by
  exact actual_uniform_original_relative_reduction _ (actual_component_controlled q A hA x hx) p hp m

end RauzyN4.OriginalRelativeEndCertified
