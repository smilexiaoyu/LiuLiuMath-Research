import RauzyN4.RetainedComponentFillings

/-! Frozen original-coordinate output for operating the given late disk;
and an unconditional eventual relative filling decomposition of obstructed
terminal domains. No single compact pi1-isomorphism core is requested. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalRetainedLayerGoal
open SphericalCoreDomains FiniteCapDecomposition OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalCompactLayer OriginalLayerPolyhedron OriginalRelativeLayerSource
open OriginalIncompressibleEndSurfaces ObstructedEssentialEndGoal MixedCoreGoal RelativeInnerCoreGoal
open BoundaryDeletionRetention RetainedChartFillings RelativeInnerPresentation
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
local instance : DecidableEq R3Coordinates:=Classical.decEq _

def PerformedOriginalDisk {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}
    (C D:EndSurfaceCore O hO p)(i:Index O)(K:Set R3Coordinates):Prop:=
  ∃(N T:MultiCoreIn (coordinateCarrier C D i))(B:Set R3Coordinates),
    N.carrier=coordinateCarrier C D i ∧ Protected (rootCoordinates C i) N ∧
    ActualComponentMixedStep T N ∧ Retains N.carrier T.carrier ∧
    IsPLBall 3 B ∧ K⊆B ∧ B⊆N.carrier ∧ Disjoint B (rootCoordinates C i) ∧
    T.carrier∩Bᶜ=N.carrier∩Bᶜ ∧ Protected (rootCoordinates C i) T ∧ cost T<cost N

def FrozenOriginalSuppliedDiskOperation:Prop:=
  ∀(O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O)
    (C D:EndSurfaceCore O hO p)(hCD:C.carrier⊆interior D.carrier)(i:Index O)
    (K:Set R3Coordinates)(r:(Fin 3→ℝ)→R3Coordinates),
    IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) K → K⊆coordinateCarrier C D i →
    K∩frontier (coordinateCarrier C D i)=r '' stdSimplexBoundary 2 →
    ∀hbd:r '' stdSimplexBoundary 2⊆(surfaceComplex D i).space,
      ¬(ContinuousMap.inclusion hbd).Nullhomotopic → PerformedOriginalDisk C D i K

def RetainedOriginalData {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}
    (C D:EndSurfaceCore O hO p)(i:Index O)(b:coordinateCarrier C D i)
    (d:OriginalRelativeLayerReduction.Reduction C D i b):Prop:=
  Retains (carrier C D i) (coordinateChart p '' d.data.terminal.carrier) ∧
  ChartSphereFilling p d.data.terminal.carrier ∧
  (∀a:ConnectedComponents d.data.terminal.carrier,
    ChartSphereFilling p (connectedComponentComplex d.data.terminal.complex a).space) ∧
  Subgroup.closure ((FundamentalGroup.map (OriginalRelativeLayerReduction.toOriginalBranch C D i) b) ''
    generators d.data.terminal b d.data.anchors d.data.connectors d.data.loops)=⊤ ∧
  d.data.loops.length+(cost d.data.terminal-ActualBoundaryComplexity.pieceCost (rootCoordinates C i))≤
    cost d.source-ActualBoundaryComplexity.pieceCost (rootCoordinates C i)

def FrozenOriginalUniformRetainedDecomposition:Prop:=
  ∀(O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O),
    ChartwiseSphereFilling O → ¬GeometricEngulfingGoal.BallEngulfing O p →
    ∃M:ℕ,∀m:ℕ,M ≤ m → ∃N:ℕ,m < N ∧ ∀n:ℕ,N ≤ n → ∀i:Index O,
      ∀b:coordinateCarrier (sequence O hO p hp m) (sequence O hO p hp n) i,
        ∃d:OriginalRelativeLayerReduction.Reduction (sequence O hO p hp m) (sequence O hO p hp n) i b,
          RetainedOriginalData _ _ i b d

end RauzyN4.OriginalRetainedLayerGoal
