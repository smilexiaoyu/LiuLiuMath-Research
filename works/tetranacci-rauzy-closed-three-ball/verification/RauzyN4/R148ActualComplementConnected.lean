import RauzyN4.R148IntegerNeighborhoodCompactKernel
import RauzyN4.R148IntegerSphereBoundaryNeighborhood
import RauzyN4.R148IntegerTopCapKernelForget
import RauzyN4.R148ActualExteriorConnected

/-! The two actual global complementary domains. Integral neighborhood H²
and the actual top cap identify the reduced H₀ of the actual complement.
No sphere recognition or exterior-connectedness hypothesis is used. -/
noncomputable section
open Set Topology CategoryTheory
open DifferentialGeometry.Topology
namespace RauzyN4.R148ActualComplementConnected
open R148ActualSphereCompactification R148ActualSphereSides
open R148IntegerNeighborhoodCompactKernel R148IntegerSphereBoundaryNeighborhood
open R148IntegerTopCapKernelForget R148ActualExteriorConnected R148ProperCompactComplement
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- Degree-two integral compactum duality, with the literal all-neighborhood
colimit and the actual complement; no ANR hypothesis on K. -/
def sphereNeighborhoodH2ReducedIso (K : Set SphereThree) (hK : IsClosed K) :
    ModuleCat.of ℤ (R148IntegerNeighborhoodCohomology.NeighborhoodCohomology
      (R148SphereNeighborhoodCompactCohomology.subsetEmbedding K) 2) ≅
      SphereSeparation.reducedSingularH0 (TopCat.of ↥(Kᶜ)) :=
  (neighborhoodCompactKernelEquiv K hK).toModuleIso ≪≫
    sphereThreeExtensionForgetKernelReducedIso K hK

def actualOmegaReducedIntegerIso :
    SphereSeparation.reducedSingularH0 (TopCat.of omega) ≅ ModuleCat.of ℤ ℤ :=
  (sphereNeighborhoodH2ReducedIso actualSphereBoundary actualSphereBoundary_isClosed).symm ≪≫
    actualSphereBoundaryNeighborhoodH2Equiv.toModuleIso

theorem actualOutside_isConnected : IsConnected outside :=
  outside_isConnected_of_omega_reducedSingularH0_iso_int ⟨actualOmegaReducedIntegerIso⟩

theorem actualOutside_isPathConnected : IsPathConnected outside :=
  outside_isPathConnected_of_omega_reducedSingularH0_iso_int ⟨actualOmegaReducedIntegerIso⟩

theorem proper_boundary_complement_isConnected (K : Set SphereThree)
    (hK : K ⊆ actualSphereBoundary) (hp : K ≠ actualSphereBoundary) :
    IsConnected Kᶜ :=
  ⟨⟨infinity, fun h => infinity_not_mem_actualSphereBoundary (hK h)⟩,
    proper_boundary_complement_preconnected actualOutside_isConnected.isPreconnected K hK hp⟩

theorem proper_closed_boundary_complement_isPathConnected (K : Set SphereThree)
    (hKc : IsClosed K) (hK : K ⊆ actualSphereBoundary) (hp : K ≠ actualSphereBoundary) :
    IsPathConnected Kᶜ := by
  letI : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  exact hKc.isOpen_compl.isConnected_iff_isPathConnected.mp
    (proper_boundary_complement_isConnected K hK hp)

end RauzyN4.R148ActualComplementConnected
