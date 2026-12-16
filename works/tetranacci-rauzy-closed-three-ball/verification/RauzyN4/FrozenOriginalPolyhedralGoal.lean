import RauzyN4.FrozenPolyhedralGeneratorGoal
import RauzyN4.OriginalConnectedGenerator

/-! Exact original finite polyhedral generator target. The original source
layer, all terminal pieces, root germ, based generators and retained sphere
fillings remain visible. No pi1-injection of the whole network is requested. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalPolyhedralGeneratorGoal
open SphericalCoreDomains FiniteCapDecomposition OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalCompactLayer OriginalLayerPolyhedron OriginalIncompressibleEndSurfaces
open OriginalRetractiveLayer PolyhedralGeneratorGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
local instance : DecidableEq R3Coordinates:=Classical.decEq _
variable {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}

def network (C D:EndSurfaceCore O hO p)(i:Index O)(b:coordinateCarrier C D i)
    (d:Reduction C D i b)(R:Realization d.data):Set SphereThree:=coordinateChart p '' R.carrier

def inLayer (C D:EndSurfaceCore O hO p)(i:Index O)(b:coordinateCarrier C D i)
    (d:Reduction C D i b)(R:Realization d.data):network C D i b d R⊆carrier C D i:=
  (image_mono (R.inside.trans d.source_eq.symm.subset)).trans d.source_image.subset

def Facts (C D:EndSurfaceCore O hO p)(i:Index O)(b:coordinateCarrier C D i)
    (d:Reduction C D i b)(R:Realization d.data):Prop:=
  IsPolyhedron R.carrier ∧ IsCompact (network C D i b d R) ∧ IsPathConnected (network C D i b d R) ∧
    d.data.terminal.carrier⊆R.carrier ∧
    (∀x:network C D i b d R,Function.Surjective (FundamentalGroup.map (ContinuousMap.inclusion (inLayer C D i b d R)) x)) ∧
    (∀a:ConnectedComponents d.data.terminal.carrier,∃hsub:piece C D i b d a⊆network C D i b d R,
      ∃r:C(network C D i b d R,piece C D i b d a),Function.LeftInverse r (Set.inclusion hsub)) ∧
    ∃V:Set SphereThree,IsOpen V ∧ surface C i⊆V ∧ network C D i b d R∩V=carrier C D i∩V

def EndGeneration (C D:EndSurfaceCore O hO p)(i:Index O)(b:coordinateCarrier C D i)
    (d:Reduction C D i b)(R:Realization d.data):Prop:=
  ∀x:network C D i b d R,Function.Surjective (FundamentalGroup.map (ContinuousMap.inclusion
    ((inLayer C D i b d R).trans (carrier_in_earlier_branch C D i))) x)

def FrozenUniformOriginalPolyhedral:Prop:=
  ∀(O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O),
    ChartwiseSphereFilling O → ¬GeometricEngulfingGoal.BallEngulfing O p →
    ∃M:ℕ,∀m:ℕ,M ≤ m → ∃N:ℕ,m < N ∧ ∀n:ℕ,N ≤ n → ∀i:Index O,
      let C:=sequence O hO p hp m
      let D:=sequence O hO p hp n
      ∀b:coordinateCarrier C D i,∃(d:Reduction C D i b)(R:Realization d.data),
        Facts C D i b d R ∧ EndGeneration C D i b d R ∧
        OriginalRetainedLayerGoal.RetainedOriginalData C D i b d.toRetained.toReduction

end RauzyN4.OriginalPolyhedralGeneratorGoal
