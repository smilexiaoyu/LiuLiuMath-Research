import RauzyN4.OriginalFaithfulTailTransitions
import RauzyN4.OriginalFaithfulSlabCertified
import RauzyN4.OriginalFaithfulBoundaryNonSphere

/-!
One original-input producer for the SAME cofinal system and one common
late-stage threshold: actual compact finite PL slabs with incompressible
boundary, literal early-face isomorphisms, literal late-face injections,
literal selected-tail injections, retained sphere fillings and nonspherical
faces.  This is not a product-recognition or boundary-completion theorem.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalFaithfulSlabIncompressibleCertified

open SphericalCoreDomains FiniteCapDecomposition OriginalPLSurfaceCore
open OriginalSurfaceCoreExhaustion OriginalComplementComponents
open OriginalFaithfulEndSystem OriginalFaithfulTailCollar MixedCoreGoal
open GeometricEngulfingGoal

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
local instance incompressibleSlabCertifiedDecidableEq :
    DecidableEq R3Coordinates := Classical.decEq _

def IncompressibleSlabData (O : Set SphereThree) (hO : ControlledDomain O)
    (p : SphereThree) (hp : p ∉ O) : Prop :=
  ∃ d : System O hO p hp, ∃ J : ℕ,
    ∀ j : ℕ, J ≤ j → ∀ k : ℕ, ∀ hjk : j < k, ∀ i : Index O,
      (∃ N : SlabTriangulation d j k i, InnerIncompressible N.toCore) ∧
      (∀ x : d.slab j k i,
        Function.Bijective (FundamentalGroup.map (d.slabInclusion j k i) x)) ∧
      (∀ x : d.newSurface j i,
        Function.Bijective (FundamentalGroup.map (d.earlyBoundaryToSlab hjk i) x)) ∧
      (∀ x : d.newSurface k i,
        Function.Injective (FundamentalGroup.map (d.lateBoundaryToSlab hjk i) x)) ∧
      (∀ x : d.closedTail k i,
        Function.Injective (FundamentalGroup.map (d.selectedTailTransition hjk i) x)) ∧
      RetainedChartFillings.ChartSphereFilling p (d.slabCoordinates j k i) ∧
      (¬ IsPLSphere 2 (boundary (d.core j i) (d.newIndex j i))) ∧
      (¬ IsPLSphere 2 (boundary (d.core k i) (d.newIndex k i)))

theorem original_terminal_incompressible_slabs
    (O : Set SphereThree) (hO : ControlledDomain O) (p : SphereThree) (hp : p ∉ O)
    (hSF : ChartwiseSphereFilling O) (hno : ¬ BallEngulfing O p) :
    IncompressibleSlabData O hO p hp := by
  obtain ⟨d⟩ := exists_system O hO p hp hSF hno
  obtain ⟨JS, hS⟩ := d.eventually_slab_filling hSF hno
  obtain ⟨JN, hN⟩ := d.eventually_new_boundary_nonspherical hSF hno
  refine ⟨d, max JS JN, ?_⟩
  intro j hj k hjk i
  have hjS : JS ≤ j := (le_max_left JS JN).trans hj
  have hjN : JN ≤ j := (le_max_right JS JN).trans hj
  obtain ⟨N⟩ := d.exists_slabTriangulation hjk i
  exact ⟨⟨N, N.innerIncompressible hjk⟩,
    d.slab_inclusion_bijective hjk i,
    d.early_boundary_to_slab_bijective hjk i,
    d.late_boundary_to_slab_injective hjk i,
    d.selected_tail_transition_injective hjk i,
    hS j hjS k hjk i, hN j hjN i, hN k (hjN.trans hjk.le) i⟩

open R148ActualSphereCompactification CapLeafTailConfinement

def LeafData {O : Set SphereThree} (t : CapTree O) (hp : Oᶜ.Nonempty)
    (i : Fin t.leaves.length) : Prop :=
  CompletionBoundaryCharts.HasBoundaryCompletion (leafDomain t i) ∨
    IncompressibleSlabData (leafDomain t i) (leafControl t i) (leafPole t hp i)
      (leafPole_outside t hp i)

theorem each_actual_leaf {O : Set SphereThree} (t : CapTree O) (hp : Oᶜ.Nonempty)
    (i : Fin t.leaves.length) : LeafData t hp i := by
  by_cases h : BallEngulfing (leafDomain t i) (leafPole t hp i)
  · exact Or.inl (OriginalBallUnionCertified.original_frozen_boundary_completion
      (leafDomain t i) (leafControl t i) (leafPole t hp i) (leafPole_outside t hp i)
      (OriginalEngulfingExhaustion.exhaustion _ (leafControl t i) _
        (leafPole_outside t hp i) h))
  · exact Or.inr (original_terminal_incompressible_slabs _ (leafControl t i) _
      (leafPole_outside t hp i) (t.leaf_domains _ (List.get_mem t.leaves i)).2 h)

open GlobalPairEmbedding GlobalSafeRemainder

theorem actual_n4_incompressible_slabs (q : ℕ) (A : Finset GCell)
    (hA : ∀ c ∈ A, GlobalStops q c) (x : stablePlane)
    (hx : x ∈ interior (carrier A)) :
    let U := planeToSphere '' pathComponentIn (interior (carrier A)) x
    ∃ (t : CapTree U) (hp : Uᶜ.Nonempty), ∀ i : Fin t.leaves.length, LeafData t hp i := by
  let U := planeToSphere '' pathComponentIn (interior (carrier A)) x
  obtain ⟨t⟩ := exists_finite_cap_tree U (actual_component_controlled q A hA x hx)
  have hp : Uᶜ.Nonempty := by
    refine ⟨infinity, ?_⟩
    rintro ⟨y, _, he⟩
    exact planeToSphere_ne_infinity y he
  exact ⟨t, hp, each_actual_leaf t hp⟩

end RauzyN4.OriginalFaithfulSlabIncompressibleCertified
