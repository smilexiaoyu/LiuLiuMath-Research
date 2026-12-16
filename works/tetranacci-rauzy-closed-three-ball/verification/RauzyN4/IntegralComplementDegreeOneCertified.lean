import RauzyN4.IntegerDegreeOneComparison

noncomputable section
open Set Topology TopologicalSpace Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.IntegralComplementDegreeOneCertified
open R148IntegerNeighborhoodCohomology R148SphereNeighborhoodCompactCohomology
open R148SphereNeighborhoodSupportComparison R148IntegerSphereBoundaryNeighborhood
open R148ActualSphereCompactification R148ActualSphereSides R148AmbientCapNaturality
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- Connecting, genuine open excision, the full neighborhood colimit and
fixed-orientation cap duality, all over Z. No compactum ANR assumption. -/
def complementEquiv (K : Set SphereThree) (hK : IsClosed K) :
    NeighborhoodCohomology (subsetEmbedding K) 1 ≃ₗ[ℤ]
      integralSingularHomology 1 (Kᶜ : Set SphereThree) :=
  (IntegerDegreeOneComparison.neighborhoodCompactEquiv K hK).trans
    (sphereThreeOpenHc2H1 Kᶜ hK.isOpen_compl).duality

theorem complementEquiv_supportRepresentative (K : Set SphereThree) (hK : IsClosed K)
    (L : Compacts (Kᶜ : Set SphereThree))
    (x : neighborhoodFamily (subsetEmbedding K) 1 (supportNeighborhood K L)) :
    complementEquiv K hK (ofNeighborhood (subsetEmbedding K) 1 (supportNeighborhood K L) x) =
      (sphereThreeOpenHc2H1 Kᶜ hK.isOpen_compl).duality
        (integralRelativeToCompactlySupportedCohomology 2 L
          (IntegerDegreeOneSupport.stageConnecting K hK L x)) := by
  change (sphereThreeOpenHc2H1 Kᶜ hK.isOpen_compl).duality
    (IntegerDegreeOneComparison.neighborhoodToCompact K hK _) = _
  rw [IntegerDegreeOneComparison.neighborhoodToCompact_supportNeighborhood]

theorem original_frozen_goal : IntegralComplementDegreeOneGoal.IntegralComplementDegreeOneGoal :=
  fun K hK => ⟨complementEquiv K hK⟩

/-- Unconditional INTEGER H1 vanishing of the ENTIRE actual compactified
complement. This does NOT assert local side-ball maps vanish. -/
theorem original_compactified_complement_H1 :
    IntegralComplementDegreeOneGoal.OriginalCompactifiedComplementH1Goal := by
  letI : Subsingleton (BoundaryCohomology 1) :=
    boundaryPositiveCohomology_subsingleton 1 (by decide) (by decide)
  letI : Subsingleton (NeighborhoodCohomology (subsetEmbedding actualSphereBoundary) 1) :=
    (actualSphereBoundaryComparisonEquiv 1).injective.subsingleton
  exact (complementEquiv actualSphereBoundary actualSphereBoundary_isClosed).symm.injective.subsingleton

/-- Every actual loop has an exact INTEGER filling in its own path component
of omega, with all support still in omega. No disk filling is asserted. -/
theorem original_component_integer_filling (x : omega) (p : Path x x) :
    ∃ d : (integralSingularChains (pathComponent x)).X 2,
      (integralSingularChains (pathComponent x)).d 2 1 d =
        integralPathChain (ComponentIntegerFillingGoal.componentLoop p) ∧
      ∃ K : Set omega, IsCompact K ∧ K ⊆ pathComponent x ∧
        (integralSingularChainMap (singularSubspaceInclusion (pathComponent x))).f 2 d ∈
          integralSingularChainsIn 2 K :=
  ComponentIntegerFillingCertified.component_filling_of_class_zero p
    (original_compactified_complement_H1.elim _ _)

/-- Global component groups are perfect; a perfect group is NOT necessarily
trivial. This is NOT the still-unpaid local inclusion-kernel perfection. -/
theorem original_component_group_perfect (x : omega) :
    commutator (FundamentalGroup (pathComponent x) ⟨x,mem_pathComponent_self x⟩) = ⊤ := by
  letI : PathConnectedSpace (pathComponent x) :=
    isPathConnected_iff_pathConnectedSpace.mp isPathConnected_pathComponent
  apply top_unique
  intro g hg
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  let i := singularSubspaceInclusion (pathComponent x)
  let q := p.map i.continuous
  obtain ⟨d,hd,hK⟩ := original_component_integer_filling x q
  have he : ComponentIntegerFillingGoal.componentLoop q = p := by ext t; rfl
  rw [he] at hd
  exact IntegralLoopCommutator.loop_mem_commutator_of_integral_boundary p d hd

end RauzyN4.IntegralComplementDegreeOneCertified
