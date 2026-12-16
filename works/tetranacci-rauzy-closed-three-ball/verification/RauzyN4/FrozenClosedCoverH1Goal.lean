import RauzyN4.OriginalLocalDualityCertified

noncomputable section
open Set Topology
open DifferentialGeometry.Topology
namespace RauzyN4.ClosedCoverH1Goal
open R148IntegerNeighborhoodCohomology R148SphereNeighborhoodCompactCohomology
open IntegralComplementRestriction
set_option autoImplicit false
set_option Elab.async false

/-- Detect the actual all-neighborhood integer class by the two literal
closed-cover restrictions. Neither member is presumed to be an ANR. -/
def ClosedCoverH1Detection : Prop :=
  ∀ (S E : Set SphereThree), IsClosed S → IsClosed E →
    IsPathConnected (S ∩ E) →
    ∀ z : NeighborhoodCohomology (subsetEmbedding (S ∪ E)) 1,
      restrict (show S ⊆ S ∪ E from subset_union_left) 1 z = 0 →
      restrict (show E ⊆ S ∪ E from subset_union_right) 1 z = 0 → z = 0

end RauzyN4.ClosedCoverH1Goal
