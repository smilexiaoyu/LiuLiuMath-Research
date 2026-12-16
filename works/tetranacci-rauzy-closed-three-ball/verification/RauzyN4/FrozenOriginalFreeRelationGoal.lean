import RauzyN4.OriginalEndRelativePresentation
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

/-! Original-object goal frozen before its consumers. The target is the
ACTUAL evaluation kernel of the fixed normalized original presentation,
not an abstract free group supplied as a new model. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalFreeRelationGoal
open SphericalCoreDomains OriginalPLSurfaceCore OriginalComplementComponents
open OriginalLayerPolyhedron OriginalIncompressibleEndSurfaces OriginalTwoSidedReduction
open OriginalEndRelativePresentation
set_option autoImplicit false
set_option Elab.async false
local instance : DecidableEq R3Coordinates:=Classical.decEq _

def FrozenOriginalFreeRelationKernel : Prop:=
  ∀(O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O)
    (C D:EndSurfaceCore O hO p)(i:Index O)(b:coordinateCarrier C D i)(d:Reduction C D i b),
      Function.Surjective (evaluation C D i b d) ∧ IsFreeGroup (evaluation C D i b d).ker

end RauzyN4.OriginalFreeRelationGoal
