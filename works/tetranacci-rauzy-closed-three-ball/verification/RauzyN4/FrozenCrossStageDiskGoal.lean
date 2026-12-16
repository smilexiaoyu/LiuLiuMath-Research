import RauzyN4.FrozenCrossStageGoal

/-! Independently frozen finite geometric obstruction in the SAME original
coordinate layer. The disk meets its full boundary only in its essential
late rim, and misses the earlier original surface. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.CrossStageDiskGoal
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalIncompressibleEndSurfaces OriginalLayerMaps
open OriginalLayerPolyhedron ObstructedEssentialEndGoal CrossStageGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
local instance : DecidableEq R3Coordinates:=Classical.decEq _
variable {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}

def ActualLateDisk (C D:EndSurfaceCore O hO p)(i:Index O):Prop:=
  ∃(K:Set R3Coordinates)(r:(Fin 3→ℝ)→R3Coordinates),
    IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) K ∧
    K⊆coordinateCarrier C D i ∧
    K∩frontier (coordinateCarrier C D i)=r '' stdSimplexBoundary 2 ∧
    Disjoint K (surfaceComplex C i).space ∧
    ∃hbd:r '' stdSimplexBoundary 2⊆(surfaceComplex D i).space,
      ¬(ContinuousMap.inclusion hbd).Nullhomotopic

def FiniteLateObstruction (C D:EndSurfaceCore O hO p)
    (hCD:C.carrier⊆interior D.carrier)(i:Index O):Prop:=
  (∃b:surface D i,∃g:FundamentalGroup (surface D i) b,
    g≠1 ∧ FundamentalGroup.map (laterInclusion C D hCD i) b g=1) ∧ ActualLateDisk C D i

def FrozenOriginalFiniteObstruction:Prop:=
  ∀(O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O),
    ∀(C D:EndSurfaceCore O hO p)(hCD:C.carrier⊆interior D.carrier)(i:Index O),
    ¬(∀x:closedEndBranch D i,Function.Injective (FundamentalGroup.map (transition C D hCD i) x)) →
      FiniteLateObstruction C D hCD i

end RauzyN4.CrossStageDiskGoal
