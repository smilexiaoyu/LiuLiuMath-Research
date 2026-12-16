import RauzyN4.BoundaryIntegerKernelCertified

noncomputable section
open Set Topology
open DifferentialGeometry.Topology
namespace RauzyN4.IntegralComplementDegreeOneGoal
open R148IntegerNeighborhoodCohomology R148SphereNeighborhoodCompactCohomology
set_option autoImplicit false
set_option Elab.async false

/-- Integral degree-one complement duality on the actual sphere; the
source is the genuine all-neighborhood colimit, not singular cohomology of
a possibly non-ANR compactum. -/
def IntegralComplementDegreeOneGoal : Prop :=
  ∀ K : Set SphereThree, IsClosed K →
    Nonempty (NeighborhoodCohomology (subsetEmbedding K) 1 ≃ₗ[ℤ]
      integralSingularHomology 1 (Kᶜ : Set SphereThree))

/-- The entire actual compactified complement, not its local side balls. -/
def OriginalCompactifiedComplementH1Goal : Prop :=
  Subsingleton (integralSingularHomology 1 R148ActualSphereSides.omega)

end RauzyN4.IntegralComplementDegreeOneGoal
