import RauzyN4.SharedCompactSupportGeometry

noncomputable section
open Set Topology TopologicalSpace Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.SharedCompactSupportConnecting
open IntegralComplementRestriction SharedCompactSupportGeometry
open R148SphereNeighborhoodSupportComparison
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {K L : Set SphereThree}

/-- Cross-CLOSED-SET comparison, not merely enlargement of a support inside
one fixed complement. Both connecting maps use the same actual ambient support. -/
theorem stageConnecting_pullback (hK : IsClosed K) (hL : IsClosed L) (hKL : K ⊆ L)
    (C : Compacts (Lᶜ : Set SphereThree))
    (x : integralSingularCohomology 1 (neighborhoodOfSupport L C)) :
    integralRelativeCohomologyMap 2 (complementInclusion hKL) (support_compl_mapsTo hKL C)
      (IntegerDegreeOneSupport.stageConnecting K hK (pushSupport hKL C)
        (integralSingularCohomologyMap 1 (commonNeighborhoodInclusion hKL C) x)) =
      IntegerDegreeOneSupport.stageConnecting L hL C x := by
  let f := complementInclusion hKL
  let M := pushSupport hKL C
  have hI : MapsTo f (C : Set ↥(Lᶜ))ᶜ (M : Set ↥(Kᶜ))ᶜ := support_compl_mapsTo hKL C
  have hKmap : MapsTo (IntegerDegreeOneSupport.complementInclusion K)
      (M : Set ↥(Kᶜ))ᶜ (neighborhoodOfSupport K M) :=
    mapsTo_iff_image_subset.mpr (image_compl_subset Subtype.val_injective)
  have hLmap : MapsTo (IntegerDegreeOneSupport.complementInclusion L)
      (C : Set ↥(Lᶜ))ᶜ (neighborhoodOfSupport L C) :=
    mapsTo_iff_image_subset.mpr (image_compl_subset Subtype.val_injective)
  have hN : MapsTo (ContinuousMap.id SphereThree)
      (neighborhoodOfSupport K M) (neighborhoodOfSupport L C) := reindex_support_le hKL C
  have hδx : integralRelativeCohomologyMap 2 (ContinuousMap.id SphereThree) hN
      (integralRelativeCohomologyConnecting 1 (neighborhoodOfSupport L C) x) =
        integralRelativeCohomologyConnecting 1 (neighborhoodOfSupport K M)
          (integralSingularCohomologyMap 1 (commonNeighborhoodInclusion hKL C) x) :=
    LinearMap.congr_fun (integralRelativeCohomologyConnecting_natural 1
      (ContinuousMap.id SphereThree) hN) x
  have hc1 := integralRelativeCohomologyMap_comp 2 f
    (IntegerDegreeOneSupport.complementInclusion K) hI hKmap
  have hc2 := integralRelativeCohomologyMap_comp 2
    ((IntegerDegreeOneSupport.complementInclusion K).comp f)
    (ContinuousMap.id SphereThree) (hKmap.comp hI) hN
  change integralRelativeCohomologyMap 2 f hI
    (integralRelativeCohomologyMap 2 (IntegerDegreeOneSupport.complementInclusion K) hKmap
      (integralRelativeCohomologyConnecting 1 (neighborhoodOfSupport K M)
        (integralSingularCohomologyMap 1 (commonNeighborhoodInclusion hKL C) x))) =
    integralRelativeCohomologyMap 2 (IntegerDegreeOneSupport.complementInclusion L) hLmap
      (integralRelativeCohomologyConnecting 1 (neighborhoodOfSupport L C) x)
  rw [← hδx]
  exact (LinearMap.congr_fun hc1 _).symm.trans (LinearMap.congr_fun hc2 _).symm

def compactExtension (hKL : K ⊆ L) (hL : IsClosed L) :
    integralCompactlySupportedCohomology 2 (Lᶜ : Set SphereThree) →ₗ[ℤ]
      integralCompactlySupportedCohomology 2 (Kᶜ : Set SphereThree) :=
  integralCompactlySupportedCohomologyPushforward 2 (complementInclusion hKL)
    (complementInclusion_open hKL hL)

/-- Open extension by zero cancels the ACTUAL excision pullback of the same
relative class. The compact support in the final expression is C.map i. -/
theorem support_stage_natural (hK : IsClosed K) (hL : IsClosed L) (hKL : K ⊆ L)
    (C : Compacts (Lᶜ : Set SphereThree))
    (x : integralSingularCohomology 1 (neighborhoodOfSupport L C)) :
    compactExtension hKL hL
      (integralRelativeToCompactlySupportedCohomology 2 C
        (IntegerDegreeOneSupport.stageConnecting L hL C x)) =
      integralRelativeToCompactlySupportedCohomology 2 (pushSupport hKL C)
        (IntegerDegreeOneSupport.stageConnecting K hK (pushSupport hKL C)
          (integralSingularCohomologyMap 1 (commonNeighborhoodInclusion hKL C) x)) := by
  rw [← stageConnecting_pullback hK hL hKL C x]
  exact integralCompactlySupportedCohomologyPushforward_relative 2
    (complementInclusion hKL) (complementInclusion_open hKL hL) C _

end RauzyN4.SharedCompactSupportConnecting
