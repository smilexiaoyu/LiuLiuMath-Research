import RauzyN4.RetainedInnerPresentation
import RauzyN4.RetainedComponentFillings

/-! Produce the existing ORIGINAL layer reduction with an additional
same-filling invariant. The earlier root, exact source layer, trace,
connectors and supplementary loops all remain those of the actual record. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalRetainedLayerReduction
open R148ActualSphereCompactification SphericalCoreDomains OriginalPLSurfaceCore
open OriginalSurfaceCoreExhaustion OriginalComplementComponents OriginalCompactLayer OriginalLayerPolyhedron
open OriginalIncompressibleEndSurfaces OriginalRelativeLayerSource
open MixedCoreGoal RelativeInnerCoreGoal RelativeInnerPresentation
open RetainedInnerPresentation RetainedChartFillings BoundaryDeletionRetention
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
local instance : DecidableEq R3Coordinates:=Classical.decEq _
variable {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}

structure Reduction (C D:EndSurfaceCore O hO p)(i:Index O)(b:coordinateCarrier C D i)
    extends OriginalRelativeLayerReduction.Reduction C D i b where
  retention:Retains source.carrier data.terminal.carrier
  source_protected:Protected (rootCoordinates C i) source

theorem produce (C D:EndSurfaceCore O hO p)(hp:p∉O)
    (hCD:C.carrier⊆interior D.carrier)(i:Index O)(b:coordinateCarrier C D i):
    Nonempty (Reduction C D i b):=by
  obtain ⟨N,hNc,hNs,hNi,hNp⟩:=exists_original_protected_source C D hp hCD i
  obtain ⟨d⟩:=RetainedInnerPresentation.produce (by simp [R3Coordinates])
    (rootCoordinates C i) N hNc hNs hNp ⟨b.val,hNs.symm.subset b.property⟩
  exact ⟨⟨⟨N,hNc,hNs,hNi,d.toResult⟩,d.retention,hNp⟩⟩

def imageCarrier (C D:EndSurfaceCore O hO p)(i:Index O)(b:coordinateCarrier C D i)
    (d:Reduction C D i b):Set SphereThree:=coordinateChart p '' d.data.terminal.carrier

theorem same_original_filling_retained (C D:EndSurfaceCore O hO p)(i:Index O)
    (b:coordinateCarrier C D i)(d:Reduction C D i b):
    Retains (carrier C D i) (imageCarrier C D i b d):=by
  have h:=retains_image (coordinateChart p) (coordinateChart_open p) d.retention
  rwa [d.source_image] at h

theorem original_terminal_filling (C D:EndSurfaceCore O hO p)(i:Index O)
    (b:coordinateCarrier C D i)(d:Reduction C D i b)
    (hfill:OriginalLateLayerFillingGoal.LayerSphereFilling C D):
    ChartSphereFilling p d.data.terminal.carrier:=by
  apply chart_filling_of_retained p d.retention
  intro S hS hSin
  rw [d.source_image] at hSin
  obtain ⟨B,hBc,hBS,hB,hBi⟩:=hfill i S hS hSin
  exact ⟨B,hBc,hBS,hB,by rwa [d.source_image]⟩

theorem every_original_component_fills (C D:EndSurfaceCore O hO p)(i:Index O)
    (b:coordinateCarrier C D i)(d:Reduction C D i b)
    (hfill:OriginalLateLayerFillingGoal.LayerSphereFilling C D):
    ∀a:ConnectedComponents d.data.terminal.carrier,
      ChartSphereFilling p (connectedComponentComplex d.data.terminal.complex a).space:=
  RetainedComponentFillings.component_sphere_filling p d.data.terminal.complex
    (original_terminal_filling C D i b d hfill)

theorem original_end_generation (C D:EndSurfaceCore O hO p)(hp:p∉O)(i:Index O)
    (hcap:OriginalEndPi1Goal.LayerCapture C D i)(b:coordinateCarrier C D i)(d:Reduction C D i b):
    Subgroup.closure ((FundamentalGroup.map (OriginalRelativeLayerReduction.toOriginalBranch C D i) b) ''
      generators d.data.terminal b d.data.anchors d.data.connectors d.data.loops)=⊤:=
  OriginalRelativeLayerReduction.original_end_ordinary_generation C D hp i hcap b d.toReduction

theorem relative_loop_budget (C D:EndSurfaceCore O hO p)(i:Index O)
    (b:coordinateCarrier C D i)(d:Reduction C D i b):
    d.data.loops.length+(cost d.data.terminal-ActualBoundaryComplexity.pieceCost (rootCoordinates C i))≤
      cost d.source-ActualBoundaryComplexity.pieceCost (rootCoordinates C i):=
  RelativeProtectedCost.relative_loops_budget _ d.source d.source_protected _ d.data

end RauzyN4.OriginalRetainedLayerReduction
