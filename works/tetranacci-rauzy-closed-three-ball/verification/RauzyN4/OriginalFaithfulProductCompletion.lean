import RauzyN4.OriginalFaithfulSlabProducts
import RauzyN4.OriginalFaithfulEndCompletion
import RauzyN4.RayHalfOpenHomeomorph

/-!
The downstream construction is complete conditional on genuine products of
the actual slabs. This is a reduction of the unchanged TerminalCompletion,
not a proof that the remaining geometric input exists.
-/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology

namespace RauzyN4.OriginalFaithfulEndSystem
open SphericalCoreDomains FiniteCapDecomposition OriginalPLSurfaceCore
open OriginalSurfaceCoreExhaustion OriginalComplementComponents
open OriginalIncompressibleEndSurfaces OriginalFaithfulTailCollar
open CompletionGluing CompletionBoundaryCharts
open GeometricEngulfingGoal

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}
  {hp : p ∉ O}

/-- No whole-tail coordinates, matching choices, compactification carrier,
root embedding or boundary chart is a premise. They have all been built
from the supplied actual adjacent slab products. -/
theorem System.completion_of_markedSlabProducts (d : System O hO p hp) (j : ℕ)
    (products : ∀ (i : Index O) (n : ℕ), Nonempty (d.MarkedSlabProduct (j + n) i)) :
    HasBoundaryCompletion O := by
  apply d.completion_of_closedTail_completions j
  intro i
  letI : CompactSpace (d.boundaryWithin j i) :=
    isCompact_iff_compactSpace.mp (d.boundaryWithin_compact j i)
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (d.boundaryWithin j i) :=
    d.boundaryWithinChartedSpace j i
  let a : ∀ n, d.MarkedSlabProduct (j + n) i := fun n => Classical.choice (products i n)
  let e : d.closedTail j i ≃ₜ (d.boundaryWithin j i × InfiniteProductGluing.Ray) :=
    (d.completionClosedTailWithinHomeomorph j i).symm.trans (d.closedTailRayProduct j i a).symm
  exact HalfOpenSurfaceCompletion.transport_ray_product_completion (d.boundaryWithin j i) e

/-- The only still unproved construction in this reduction is a genuine
marked product of each sufficiently late actual compact slab. -/
def ActualMarkedSlabProducts : Prop :=
  ∀ (O : Set SphereThree) (hO : ControlledDomain O) (p : SphereThree) (hp : p ∉ O),
    ChartwiseSphereFilling O → ¬ BallEngulfing O p →
    ∀ d : System O hO p hp, ∃ j : ℕ,
      ∀ (i : Index O) (n : ℕ), Nonempty (d.MarkedSlabProduct (j + n) i)

/-- Strict reduction to actual slab-product construction, with the original
TerminalCompletion definition and all its original premises unchanged. -/
theorem terminalCompletion_of_actualMarkedSlabProducts
    (products : ActualMarkedSlabProducts) :
    ∀ (O : Set SphereThree), ControlledDomain O → Oᶜ.Nonempty →
      ChartwiseSphereFilling O → HasBoundaryCompletion O := by
  intro O hO hproper hSF
  obtain ⟨p, hp⟩ := hproper
  by_cases hball : BallEngulfing O p
  · exact OriginalBallUnionCertified.original_frozen_boundary_completion O hO p hp
      (OriginalEngulfingExhaustion.exhaustion O hO p hp hball)
  · obtain ⟨d⟩ := exists_system O hO p hp hSF hball
    obtain ⟨j, hj⟩ := products O hO p hp hSF hball d
    exact d.completion_of_markedSlabProducts j hj

end RauzyN4.OriginalFaithfulEndSystem
