import RauzyN4.OriginalFaithfulSlabEquivalence
import RauzyN4.OriginalFaithfulSlabFilling

/-!
One original-input producer for the same actual cofinal system, its
literal compact finite PL slabs, the two literal inclusion isomorphisms,
and actual filling balls retained in every sufficiently late slab.
This does not assert a product homeomorphism or a boundary completion.
-/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalFaithfulSlabCertified

open SphericalCoreDomains FiniteCapDecomposition OriginalPLSurfaceCore
open OriginalSurfaceCoreExhaustion OriginalComplementComponents
open OriginalFaithfulEndSystem GeometricEngulfingGoal

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- The same system and one threshold serve every original end and
every later pair of chosen stages. All maps are literal inclusions. -/
def SlabData (O : Set SphereThree) (hO : ControlledDomain O)
    (p : SphereThree) (hp : p ∉ O) : Prop :=
  ∃ d : System O hO p hp, ∃ J : ℕ,
    ∀ j : ℕ, J ≤ j → ∀ k : ℕ, ∀ hjk : j < k, ∀ i : Index O,
      Nonempty (SlabTriangulation d j k i) ∧
      (∀ x : d.slab j k i,
        Function.Bijective (FundamentalGroup.map (d.slabInclusion j k i) x)) ∧
      (∀ x : d.newSurface j i,
        Function.Bijective (FundamentalGroup.map (d.earlyBoundaryToSlab hjk i) x)) ∧
      RetainedChartFillings.ChartSphereFilling p (d.slabCoordinates j k i)

theorem original_terminal_faithful_slabs
    (O : Set SphereThree) (hO : ControlledDomain O) (p : SphereThree) (hp : p ∉ O)
    (hSF : ChartwiseSphereFilling O) (hno : ¬ BallEngulfing O p) :
    SlabData O hO p hp := by
  obtain ⟨d⟩ := exists_system O hO p hp hSF hno
  obtain ⟨J, hJ⟩ := d.eventually_slab_filling hSF hno
  exact ⟨d, J, fun j hj k hjk i =>
    ⟨d.exists_slabTriangulation hjk i, d.slab_inclusion_bijective hjk i,
      d.early_boundary_to_slab_bijective hjk i, hJ j hj k hjk i⟩⟩

open R148ActualSphereCompactification CapLeafTailConfinement

def LeafData {O : Set SphereThree} (t : CapTree O) (hp : Oᶜ.Nonempty)
    (i : Fin t.leaves.length) : Prop :=
  CompletionBoundaryCharts.HasBoundaryCompletion (leafDomain t i) ∨
    SlabData (leafDomain t i) (leafControl t i) (leafPole t hp i)
      (leafPole_outside t hp i)

theorem each_actual_leaf {O : Set SphereThree} (t : CapTree O) (hp : Oᶜ.Nonempty)
    (i : Fin t.leaves.length) : LeafData t hp i := by
  by_cases h : BallEngulfing (leafDomain t i) (leafPole t hp i)
  · exact Or.inl (OriginalBallUnionCertified.original_frozen_boundary_completion
      (leafDomain t i) (leafControl t i) (leafPole t hp i) (leafPole_outside t hp i)
      (OriginalEngulfingExhaustion.exhaustion _ (leafControl t i) _
        (leafPole_outside t hp i) h))
  · exact Or.inr (original_terminal_faithful_slabs _ (leafControl t i) _
      (leafPole_outside t hp i) (t.leaf_domains _ (List.get_mem t.leaves i)).2 h)

open GlobalPairEmbedding GlobalSafeRemainder

theorem actual_n4_faithful_slabs (q : ℕ) (A : Finset GCell)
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

end RauzyN4.OriginalFaithfulSlabCertified
