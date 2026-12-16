import RauzyN4.OriginalEndSurfaceCertified

/-! Frozen literal compact-layer target. Its carrier is fixed BEFORE the
producer theorem: original ambient region closure minus the next original
region, at the same original complement label. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalCompactLayerGoal
open SphericalCoreDomains OriginalPLSurfaceCore OriginalComplementComponents
open OriginalSurfaceCoreExhaustion
set_option autoImplicit false
set_option Elab.async false
local instance : DecidableEq R3Coordinates := Classical.decEq _

def rawLayer (O:Set SphereThree) (hO:ControlledDomain O) (p:SphereThree) (hp:p∉O)
    (m n:ℕ) (i:Index O) : Set SphereThree :=
  closure (OriginalFiniteTails.region O (sequence O hO p hp m).carrier i) \ 
    OriginalFiniteTails.region O (sequence O hO p hp n).carrier i

def FrozenOriginalCompactLayers : Prop :=
  ∀(O:Set SphereThree) (hO:ControlledDomain O) (p:SphereThree) (hp:p∉O)
    (m n:ℕ),m<n → ∀i:Index O,
    ∃R:Geometry.SimplicialComplex ℝ R3Coordinates,R.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary 3 R ∧ IsConnected R.space ∧
      coordinateChart p '' R.space=rawLayer O hO p hp m n i ∧
      coordinateChart p '' (boundaryComplex 3 R).space=
        surface (sequence O hO p hp m) i∪surface (sequence O hO p hp n) i ∧
      IsCompact (rawLayer O hO p hp m n i) ∧ rawLayer O hO p hp m n i⊆O ∧
      frontier (rawLayer O hO p hp m n i)=
        surface (sequence O hO p hp m) i∪surface (sequence O hO p hp n) i ∧
      ∃h:surface (sequence O hO p hp m) i⊆rawLayer O hO p hp m n i,
        ∀x:surface (sequence O hO p hp m) i,
          Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion h) x)

end RauzyN4.OriginalCompactLayerGoal
