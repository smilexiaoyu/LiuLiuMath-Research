import RauzyN4.R148ActualComplementConnected
import RauzyN4.R148QZNeighborhoodTopKernel
import RauzyN4.R148QZTopCapConnected
import RauzyN4.R148NeighborhoodAmbientTransport

/-!
Actual integer singular H2 of every puncture of the actual boundary.

Each literal closed metric truncation is a proper subset of the actual
sphere boundary. Its complement is path connected by the already proved
global complementary-domain theorem. Actual top-degree Q/Z extension,
followed by compact-support forgetting on S³, is therefore injective.
The genuine neighborhood connecting map then kills neighborhood H².

The remaining arrows are the accepted actual sphere/plane neighborhood
maps, the compact/open interleaving, natural injective Q/Z UCT, and finite
singular-chain compact support. No ANR property of a closed truncation,
integer-to-Q/Z shortcut, or surface recognition is used.
-/

noncomputable section
open Set TopologicalSpace CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology

namespace RauzyN4.R148ActualPunctureH2

open BoundaryPunctureExhaustion R148ActualSphereCompactification
open R148ActualComplementConnected R148QZTopCapConnected
open R148NeighborhoodAmbientTransport R148PunctureCohomologyInterleaving
open R148PunctureHomologyExhaustion R148PunctureNeighborhoodCohomology
open R148SphereNeighborhoodCompactCohomology

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- Both factors are the actual maps: open extension to S³ and forgetting
compact support on the compact sphere. -/
theorem qzExtensionForget_injective_of_pathConnected
    (K : Set SphereThree) (hK : IsClosed K) [PathConnectedSpace ↥(Kᶜ)] :
    Function.Injective (R148QZSupportKernel.extensionForget K hK) := by
  have he := extensionByZeroInt_top_injective_of_pathConnected Kᶜ hK.isOpen_compl
  have hf := (R148QZCompactSupportForget.forget_bijective_of_compact
    (TopCat.of SphereThree) 2 (by norm_num)).injective
  intro a b hab
  apply he
  apply hf
  exact hab

/-- Q/Z neighborhood H² of a proper closed subset of the actual boundary
vanishes. Connectedness is supplied by the actual global complement theorem. -/
theorem properClosedBoundary_qzNeighborhoodH2_subsingleton
    (K : Set SphereThree) (hKc : IsClosed K)
    (hK : K ⊆ actualSphereBoundary) (hp : K ≠ actualSphereBoundary) :
    Subsingleton (NeighborhoodCohomology (subsetEmbedding K) 2) := by
  letI : PathConnectedSpace ↥(Kᶜ) := isPathConnected_iff_pathConnectedSpace.mp
    (proper_closed_boundary_complement_isPathConnected K hKc hK hp)
  exact R148QZNeighborhoodTopKernel.neighborhoodCohomology_subsingleton_of_extensionForget_injective
    K hKc (qzExtensionForget_injective_of_pathConnected K hKc)

/-- The deleted point never belongs to a closed truncation: its exclusion
uses the strictly positive specified exhaustion radius. -/
theorem deletedPoint_not_mem_sphereClosedStage (p : BoundarySpace) (n : ℕ) :
    boundaryToSphere p ∉ sphereClosedStage p n := by
  rintro ⟨x, hx, hxp⟩
  have hxp' : x = p := boundaryToSphere_injective hxp
  subst x
  change εn n ≤ dist p p at hx
  rw [dist_self] at hx
  exact (not_le_of_gt (εn_pos n)) hx

theorem sphereClosedStage_ne_actualBoundary (p : BoundarySpace) (n : ℕ) :
    sphereClosedStage p n ≠ actualSphereBoundary := by
  intro h
  apply deletedPoint_not_mem_sphereClosedStage p n
  rw [h]
  exact ⟨p, rfl⟩

/-- The all-neighborhood object here is the Q/Z object of the unchanged
literal sphere-closed stage, exactly as used by the accepted interleaving. -/
theorem sphereClosedNeighborhoodH2_subsingleton (p : BoundarySpace) (n : ℕ) :
    Subsingleton (SphereClosedNeighborhoodCohomology p n 2) :=
  properClosedBoundary_qzNeighborhoodH2_subsingleton
    (sphereClosedStage p n) (sphereClosedStage_isClosed p n)
    (sphereClosedStage_subset_boundary p n) (sphereClosedStage_ne_actualBoundary p n)

/-- Every specified compact-stage bonding map vanishes, already at the
same stage, because its actual Q/Z neighborhood H² group is zero. -/
theorem sphereClosedNeighborhoodH2_eventualZero (p : BoundarySpace) :
    EventualSphereClosedNeighborhoodZero p 2 := by
  intro n
  refine ⟨n, le_rfl, ?_⟩
  letI := sphereClosedNeighborhoodH2_subsingleton p n
  apply LinearMap.ext
  intro a
  exact Subsingleton.elim _ _

/-- The actual open-stage Q/Z restriction maps are eventually zero. This
is obtained by the genuine compact/open geometric interleaving. -/
theorem actualPunctureH2_eventualQZRestrictionZero (p : BoundarySpace) :
    EventualQZRestrictionZero p 2 :=
  eventualQZRestrictionZero_of_eventualCompactNeighborhoodZero p 2
    (eventualCompactNeighborhoodZero_of_sphere p 2 (sphereClosedNeighborhoodH2_eventualZero p))

/-- Genuine integer singular H2 of the actual puncture vanishes. The
coefficient step is the natural injective Q/Z UCT for actual inclusion
maps; the final passage uses actual finite-chain compact supports. -/
theorem actualPunctureH2_isZero (p : BoundarySpace) :
    IsZero (IntegerHomology.homology (TopCat.of (puncture p)) 2) :=
  positive_homology_isZero_of_eventualHomologyZero p 1
    ((eventualHomologyZero_iff_eventualQZRestrictionZero p 2).mpr
      (actualPunctureH2_eventualQZRestrictionZero p))

end RauzyN4.R148ActualPunctureH2
