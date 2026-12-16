import RauzyN4.FrozenRelativeNeighborhoodGoal

/-! The ORIGINAL arbitrary fixed reconstruction is thickened within its
SAME source carrier, keeps the old root as an actual protected boundary
component, and has all original source generators. No whole-end injection
or boundary completion is requested as an input. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalNeighborhoodGoal
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalLayerPolyhedron OriginalRelativeLayerSource
open OriginalRetractiveLayer PolyhedralGeneratorGoal RelativeNeighborhoodGoal MixedCoreGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
local instance : DecidableEq R3Coordinates:=Classical.decEq _
variable {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}
variable (C D:EndSurfaceCore O hO p)(i:Index O)(b:coordinateCarrier C D i)
variable (d:Reduction C D i b)(R:Realization d.data){V:Set R3Coordinates}

def core (N:Neighborhood R.carrier d.source.carrier V):MultiCoreIn (coordinateCarrier C D i):=
  ⟨N.complex,N.finite_faces,N.manifold,N.inside.trans d.source_eq.subset⟩

def image (N:Neighborhood R.carrier d.source.carrier V):Set SphereThree:=coordinateChart p '' N.complex.space

def inOriginalLayer (N:Neighborhood R.carrier d.source.carrier V):
    image C D i b d R N⊆OriginalCompactLayer.carrier C D i:=
  (image_mono N.inside).trans d.source_image.subset

def coreInImage (N:Neighborhood R.carrier d.source.carrier V):
    OriginalPolyhedralGeneratorGoal.network C D i b d R⊆image C D i b d R N:=image_mono N.core_inside

def inOriginalEnd (N:Neighborhood R.carrier d.source.carrier V):
    image C D i b d R N⊆OriginalIncompressibleEndSurfaces.closedEndBranch C i:=
  (inOriginalLayer C D i b d R N).trans (OriginalCompactLayer.carrier_in_earlier_branch C D i)

def OriginalFacts (N:Neighborhood R.carrier d.source.carrier V):Prop:=
  IsPathConnected N.complex.space ∧
  RelativeInnerCoreGoal.Protected (rootCoordinates C i) (core C D i b d R N) ∧
  N.complex.space∩d.data.neighborhood=d.source.carrier∩d.data.neighborhood ∧
  (∀x:image C D i b d R N,Function.Surjective (FundamentalGroup.map
    (ContinuousMap.inclusion (inOriginalLayer C D i b d R N)) x)) ∧
  Nonempty (DifferentialGeometry.Topology.Homotopy.StrongDeformationRetract
    {x:image C D i b d R N|x.val∈OriginalPolyhedralGeneratorGoal.network C D i b d R})

def FrozenOriginalThickening:Prop:=
  ∀(O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O)
    (C D:EndSurfaceCore O hO p)(i:Index O)(b:coordinateCarrier C D i)
    (d:Reduction C D i b)(R:Realization d.data)(V:Set R3Coordinates),
    IsOpen V → R.carrier⊆V →
    ∃N:Neighborhood R.carrier d.source.carrier V,OriginalFacts C D i b d R N

end RauzyN4.OriginalNeighborhoodGoal
