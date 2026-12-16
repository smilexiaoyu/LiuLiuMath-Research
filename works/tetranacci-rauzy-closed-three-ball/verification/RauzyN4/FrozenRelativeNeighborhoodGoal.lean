import RauzyN4.OriginalRetractiveGeneratorConsumer

/-! Frozen target: an actual finite codimension-zero PL manifold WITHIN
its original closed source, as small as requested, strongly deforming onto
the SAME input polyhedron. It may meet the old boundary. No manifold status,
collar, homotopy equivalence or faithful original-end map is an input. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.RelativeNeighborhoodGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]

structure Neighborhood (P W V:Set E) where
  complex:Geometry.SimplicialComplex ℝ E
  finite_faces:complex.faces.Finite
  manifold:IsCombinatorialManifoldWithBoundary 3 complex
  core_inside:P⊆complex.space
  inside:complex.space⊆W
  small:complex.space⊆V
  neighborhood:∀x∈P,complex.space∈𝓝[W] x
  deformation:DifferentialGeometry.Topology.Homotopy.StrongDeformationRetract
    {x:complex.space|x.val∈P}

instance neighborhoodFinite {P W V:Set E}(d:Neighborhood P W V):Finite d.complex.faces:=d.finite_faces.to_subtype

def FrozenRelativeNeighborhood:Prop:=
  ∀(K:Geometry.SimplicialComplex ℝ E)[Finite K.faces],IsCombinatorialManifoldWithBoundary 3 K →
    ∀(P V:Set E),IsPolyhedron P → P⊆K.space → IsOpen V → P⊆V →
      Nonempty (Neighborhood P K.space V)

end RauzyN4.RelativeNeighborhoodGoal
