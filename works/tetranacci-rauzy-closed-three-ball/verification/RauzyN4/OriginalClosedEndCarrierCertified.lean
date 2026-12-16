import RauzyN4.FaithfulOriginalEndGenerators

/-! Discharge the original CLOSED-end carrier/component injection goals.
The produced old two-sided reductions are consumed unchanged. No new
collar, extension, retraction or injectivity is required from the caller. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalClosedEndCarrierCertified
open SphericalCoreDomains OriginalPLSurfaceCore OriginalComplementComponents
open OriginalLayerPolyhedron OriginalIncompressibleEndSurfaces OriginalTwoSidedReduction
open OriginalClosedEndCarrier ClosedEndCarrierGoal
open OriginalLayerExhaustion OriginalRelativeTwoSidedCertified
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
local instance : DecidableEq R3Coordinates:=Classical.decEq _

theorem original_frozen_carrier_goal : FrozenOriginalClosedEndCarrierInjection := by
  intro O hO p hp C D i b d x
  exact original_coordinate_carrier_injective C D i b d hp x

theorem original_frozen_component_goal : FrozenOriginalClosedEndComponentInjection := by
  intro O hO p hp C D i b d a x
  exact original_coordinate_component_injective C D i b d hp a x

theorem actual_uniform_faithful_original_terminals
    (O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O)(m:ℕ) :
    ∃n:ℕ,m<n ∧ ∀k:ℕ,n≤k → ∀i:Index O,
      ∀b:coordinateCarrier (core O hO p hp m) (core O hO p hp k) i,
      ∃d:Reduction (core O hO p hp m) (core O hO p hp k) i b,
        ∀x:originalCarrier (core O hO p hp m) (core O hO p hp k) i b d,
          Function.Injective (FundamentalGroup.map
            (originalInclusion (core O hO p hp m) (core O hO p hp k) i b d) x) := by
  obtain ⟨n,hmn,hn⟩:=actual_uniform_original_two_sided_reduction O hO p hp m
  refine ⟨n,hmn,?_⟩
  intro k hnk i b
  obtain ⟨d⟩:=hn k hnk i b
  exact ⟨d,original_carrier_injective _ _ i b d hp⟩

theorem actual_n4_component_faithful_terminals
    (q:ℕ)(A:Finset GlobalPairEmbedding.GCell)(hA:∀c∈A,GlobalPairEmbedding.GlobalStops q c)
    (x:stablePlane)(hx:x∈interior (GlobalSafeRemainder.carrier A))(p:SphereThree)
    (hp:p∉R148ActualSphereCompactification.planeToSphere ''
      pathComponentIn (interior (GlobalSafeRemainder.carrier A)) x)(m:ℕ) :
    let O:=R148ActualSphereCompactification.planeToSphere ''
      pathComponentIn (interior (GlobalSafeRemainder.carrier A)) x
    let hO:=actual_component_controlled q A hA x hx
    ∃n:ℕ,m<n ∧ ∀k:ℕ,n≤k → ∀i:Index O,
      ∀b:coordinateCarrier (core O hO p hp m) (core O hO p hp k) i,
      ∃d:Reduction (core O hO p hp m) (core O hO p hp k) i b,
        ∀y:originalCarrier (core O hO p hp m) (core O hO p hp k) i b d,
          Function.Injective (FundamentalGroup.map
            (originalInclusion (core O hO p hp m) (core O hO p hp k) i b d) y) :=
  actual_uniform_faithful_original_terminals _ (actual_component_controlled q A hA x hx) p hp m

end RauzyN4.OriginalClosedEndCarrierCertified
