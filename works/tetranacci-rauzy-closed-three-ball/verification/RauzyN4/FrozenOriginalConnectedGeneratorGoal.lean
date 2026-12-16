import RauzyN4.OriginalRetractiveLayer
import RauzyN4.RetainedConnectedCarrier

/-! Independently fixed ORIGINAL connected-generator target. The carrier
is the actual finite path construction from the old reconstruction record,
not an arbitrary replacement by the whole original layer. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalConnectedGeneratorGoal
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalCompactLayer OriginalLayerPolyhedron
open OriginalIncompressibleEndSurfaces OriginalRetractiveLayer
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
local instance : DecidableEq R3Coordinates:=Classical.decEq _
variable {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}

def network (C D:EndSurfaceCore O hO p)(i:Index O)(b:coordinateCarrier C D i)(d:Reduction C D i b):Set SphereThree:=
  coordinateChart p '' RetainedConnectedCarrier.carrier d.data

def networkInLayer (C D:EndSurfaceCore O hO p)(i:Index O)(b:coordinateCarrier C D i)(d:Reduction C D i b):
    network C D i b d⊆carrier C D i:=
  (image_mono ((RetainedConnectedCarrier.inside d.data).trans d.source_eq.symm.subset)).trans d.source_image.subset

def pieceInNetwork (C D:EndSurfaceCore O hO p)(i:Index O)(b:coordinateCarrier C D i)
    (d:Reduction C D i b)(a:ConnectedComponents d.data.terminal.carrier):
    piece C D i b d a⊆network C D i b d:=
  image_mono ((ActualCoreComponents.component_subset d.data.terminal.complex a).trans
    (RetainedConnectedCarrier.terminal_subset d.data))

def networkInEnd (C D:EndSurfaceCore O hO p)(i:Index O)(b:coordinateCarrier C D i)(d:Reduction C D i b):
    network C D i b d⊆closedEndBranch C i:=
  (networkInLayer C D i b d).trans (carrier_in_earlier_branch C D i)

def ConnectedFacts (C D:EndSurfaceCore O hO p)(i:Index O)(b:coordinateCarrier C D i)(d:Reduction C D i b):Prop:=
  IsCompact (network C D i b d) ∧ IsPathConnected (network C D i b d) ∧
    (∀x:network C D i b d,Function.Surjective (FundamentalGroup.map (ContinuousMap.inclusion (networkInLayer C D i b d)) x)) ∧
    (∀a:ConnectedComponents d.data.terminal.carrier,
      ∃r:C(network C D i b d,piece C D i b d a),Function.LeftInverse r (Set.inclusion (pieceInNetwork C D i b d a))) ∧
    ∃V:Set SphereThree,IsOpen V ∧ surface C i⊆V ∧ network C D i b d∩V=carrier C D i∩V

def EndGeneration (C D:EndSurfaceCore O hO p)(i:Index O)(b:coordinateCarrier C D i)(d:Reduction C D i b):Prop:=
  ∀x:network C D i b d,Function.Surjective (FundamentalGroup.map (ContinuousMap.inclusion (networkInEnd C D i b d)) x)

def FrozenOriginalConnectedRetraction:Prop:=
  ∀(O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O),
    ∀(C D:EndSurfaceCore O hO p)(hCD:C.carrier⊆interior D.carrier)(i:Index O)(b:coordinateCarrier C D i),
      ∃d:Reduction C D i b,ConnectedFacts C D i b d

end RauzyN4.OriginalConnectedGeneratorGoal
