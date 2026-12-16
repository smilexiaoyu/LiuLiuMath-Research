import RauzyN4.OriginalEssentialEndStructureCertified

/-! Frozen original cross-stage criterion. The original end transition is
compared with the literal inclusion of the SAME later boundary into the
actual finite layer. No inner incompressibility premise is paid by definition. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.CrossStageGoal
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalIncompressibleEndSurfaces
open OriginalCompactLayer OriginalLayerMaps
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
variable {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}

def laterBranchSubset (C D:EndSurfaceCore O hO p)
    (hCD:C.carrier⊆interior D.carrier)(i:Index O):closedEndBranch D i⊆closedEndBranch C i:=
  subset_union_right.trans (branch_decomposition C D hCD i).symm.subset

def transition (C D:EndSurfaceCore O hO p)
    (hCD:C.carrier⊆interior D.carrier)(i:Index O):C(closedEndBranch D i,closedEndBranch C i):=
  ContinuousMap.inclusion (laterBranchSubset C D hCD i)

def FrozenOriginalTransitionCriterion:Prop:=
  ∀(O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O),
    ∀(C D:EndSurfaceCore O hO p)(hCD:C.carrier⊆interior D.carrier)(i:Index O),
    (∀x:closedEndBranch D i,Function.Injective (FundamentalGroup.map (transition C D hCD i) x)) ↔
    (∀b:surface D i,Function.Injective (FundamentalGroup.map (laterInclusion C D hCD i) b))

end RauzyN4.CrossStageGoal
