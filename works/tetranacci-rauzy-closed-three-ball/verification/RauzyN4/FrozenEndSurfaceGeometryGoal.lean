import RauzyN4.OriginalFiniteEndsCertified

/-! Frozen literal-object target for this increment. No produced end-core
record, no supplied surface model and no assumed injectivity appear as inputs. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.EndSurfaceGeometryGoal
open SphericalCoreDomains OrdinaryPLCore OriginalComplementComponents
local instance : DecidableEq R3Coordinates := Classical.decEq _
set_option autoImplicit false
set_option Elab.async false

def FrozenEndSurfaceGeometry : Prop :=
  ∀(O:Set SphereThree),ControlledDomain O → ∀p:SphereThree,p∉O →
    let f:R3Coordinates → SphereThree:=chartMap p ∘ stableChart.symm
    ∃N:ℕ → Geometry.SimplicialComplex ℝ R3Coordinates,
      (∀n,(N n).faces.Finite) ∧
      (∀n,IsCombinatorialManifoldWithBoundary 3 (N n) ∧ IsConnected (N n).space) ∧
      (∀n,f '' (N n).space⊆O) ∧
      (∀n,f '' (N n).space⊆interior (f '' (N (n+1)).space)) ∧
      (⋃n,f '' (N n).space)=O ∧
      (∀Q:Set SphereThree,IsCompact Q → Q⊆O → ∃n,Q⊆interior (f '' (N n).space)) ∧
      ∃s:∀n,ConnectedComponents ↥Oᶜ → ConnectedComponents (boundaryComplex 3 (N n)).space,
        (∀n,Function.Injective (s n)) ∧
        (∀m n,m<n → ∀i j:ConnectedComponents ↥Oᶜ,
          Disjoint (f '' (connectedComponentComplex (boundaryComplex 3 (N m)) (s m i)).space)
            (f '' (connectedComponentComplex (boundaryComplex 3 (N n)) (s n j)).space)) ∧
        ∀n (i:ConnectedComponents ↥Oᶜ),
          let L:=connectedComponentComplex (boundaryComplex 3 (N n)) (s n i)
          IsCombinatorialManifold 2 L ∧ IsConnected L.space ∧
          frontier (connectedComponentIn (f '' (N n).space)ᶜ (representative O i).val)=f '' L.space ∧
          Subtype.val '' frontier ((Subtype.val:O → SphereThree) ⁻¹'
            (connectedComponentIn (f '' (N n).space)ᶜ (representative O i).val∩O))=f '' L.space ∧
          ∃hsub:f '' L.space⊆O \ interior (f '' (N n).space),
            ∀x:↥(f '' L.space),Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hsub) x)

end RauzyN4.EndSurfaceGeometryGoal
