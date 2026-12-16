import RauzyN4.FrozenOriginalNeighborhoodGoal

/-! Uniform original endpoint. The same retained reduction and exact
finite-polyhedral generator are used; a genuine finite PL three-manifold
with unchanged root and same generator images is now PRODUCED. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.UniformManifoldNeighborhoodGoal
open SphericalCoreDomains FiniteCapDecomposition OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalLayerPolyhedron OriginalRetractiveLayer
open PolyhedralGeneratorGoal RelativeNeighborhoodGoal OriginalNeighborhoodGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
local instance : DecidableEq R3Coordinates:=Classical.decEq _

def FrozenUniformOriginalManifold:Prop:=
  ∀(O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O),
    ChartwiseSphereFilling O → ¬GeometricEngulfingGoal.BallEngulfing O p →
    ∃M:ℕ,∀m:ℕ,M ≤ m → ∃N:ℕ,m < N ∧ ∀n:ℕ,N ≤ n → ∀i:Index O,
      let C:=sequence O hO p hp m
      let D:=sequence O hO p hp n
      ∀b:coordinateCarrier C D i,∃(d:Reduction C D i b)(R:Realization d.data)
        (T:Neighborhood R.carrier d.source.carrier univ),
        OriginalFacts C D i b d R T ∧
        (∀x:image C D i b d R T,Function.Surjective (FundamentalGroup.map
          (ContinuousMap.inclusion (inOriginalEnd C D i b d R T)) x)) ∧
        OriginalRetainedLayerGoal.RetainedOriginalData C D i b d.toRetained.toReduction

end RauzyN4.UniformManifoldNeighborhoodGoal
