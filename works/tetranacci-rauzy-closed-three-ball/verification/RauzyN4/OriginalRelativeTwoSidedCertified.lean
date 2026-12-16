import RauzyN4.OriginalTwoSidedBoundaryMaps
import RauzyN4.FrozenOriginalTwoSidedGoal

/-! Original closed-end relative TWO-SIDED terminals are produced. The
open ambient is auxiliary only: the actual trace, both boundary maps and
ordinary generating system stay in the same original selected closed end.
No product theorem, kernel stabilization, or compactification is asserted. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalRelativeTwoSidedCertified
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalLayerExhaustion OriginalLayerPolyhedron
open OriginalIncompressibleEndSurfaces OriginalEndLayerGenerators OriginalTwoSidedReduction
open RelativeClosedSideGoal OriginalTwoSidedGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
local instance : DecidableEq R3Coordinates:=Classical.decEq _

theorem original_frozen_relative_goal : FrozenRelativeTwoSidedGoal (E:=R3Coordinates) :=
  RelativeTwoSidedTermination.original_frozen_goal

theorem actual_uniform_original_two_sided_reduction
    (O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O)(m:ℕ) :
    ∃n:ℕ,m<n ∧ ∀k:ℕ,n≤k → ∀i:Index O,
      ∀b:coordinateCarrier (core O hO p hp m) (core O hO p hp k) i,
      Nonempty (Reduction (core O hO p hp m) (core O hO p hp k) i b) := by
  obtain ⟨n,hmn,hn⟩:=all_ends_uniform_capture O hO p hp m
  refine ⟨n,hmn,?_⟩
  intro k hnk i b
  exact produce _ _ hp (strict_nested O hO p hp (lt_of_lt_of_le hmn hnk)) i (hn k hnk i) b

theorem original_frozen_original_goal : FrozenOriginalRelativeTwoSidedEnd := by
  intro O hO p hp m
  obtain ⟨n,hmn,hn⟩:=actual_uniform_original_two_sided_reduction O hO p hp m
  refine ⟨n,hmn,?_⟩
  intro k hnk i b
  obtain ⟨d⟩:=hn k hnk i b
  exact ⟨d.source,d.data.terminal,d.data.steps,d.source_eq,d.data.trace,d.data.root_protected,
    d.data.two_sided,d.data.cost_bound,d.data.neighborhood,d.data.neighborhood_open,
    d.data.root_inside,d.data.same_germ⟩

theorem actual_n4_component_two_sided_reduction
    (q:ℕ)(A:Finset GlobalPairEmbedding.GCell)(hA:∀c∈A,GlobalPairEmbedding.GlobalStops q c)
    (x:stablePlane)(hx:x∈interior (GlobalSafeRemainder.carrier A))(p:SphereThree)
    (hp:p∉R148ActualSphereCompactification.planeToSphere ''
      pathComponentIn (interior (GlobalSafeRemainder.carrier A)) x)(m:ℕ) :
    let O:=R148ActualSphereCompactification.planeToSphere ''
      pathComponentIn (interior (GlobalSafeRemainder.carrier A)) x
    let hO:=actual_component_controlled q A hA x hx
    ∃n:ℕ,m<n ∧ ∀k:ℕ,n≤k → ∀i:Index O,
      ∀b:coordinateCarrier (core O hO p hp m) (core O hO p hp k) i,
      Nonempty (Reduction (core O hO p hp m) (core O hO p hp k) i b) :=
  actual_uniform_original_two_sided_reduction _ (actual_component_controlled q A hA x hx) p hp m

end RauzyN4.OriginalRelativeTwoSidedCertified
