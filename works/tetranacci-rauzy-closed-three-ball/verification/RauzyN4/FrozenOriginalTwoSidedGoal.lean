import RauzyN4.FrozenRelativeTwoSidedGoal

/-! Independent original n4-domain geometric target. Only original
controlled-domain/end/layer definitions appear. All relative disk choices,
closed-side barrier proofs and the terminal two-sided manifold are OUTPUTS. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalTwoSidedGoal
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalLayerExhaustion OriginalLayerPolyhedron
open OriginalIncompressibleEndSurfaces OriginalRelativeLayerSource
open MixedCoreGoal RelativeInnerCoreGoal
set_option autoImplicit false
set_option Elab.async false

def FrozenOriginalRelativeTwoSidedEnd : Prop:=
  ∀(O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O)(m:ℕ),
    ∃n:ℕ,m<n ∧ ∀k:ℕ,n≤k → ∀i:Index O,
    ∀b:coordinateCarrier (core O hO p hp m) (core O hO p hp k) i,
    ∃(A T:MultiCoreIn ((coordinateChart p) ⁻¹' closedEndBranch (core O hO p hp m) i))(r:ℕ),
      A.carrier=coordinateCarrier (core O hO p hp m) (core O hO p hp k) i ∧
      ActualMixedTrace A T r ∧ Protected (rootCoordinates (core O hO p hp m) i) T ∧
      BiIncompressible (by simp [R3Coordinates]) T ∧ r+cost T≤cost A ∧
      ∃W:Set R3Coordinates,IsOpen W ∧ rootCoordinates (core O hO p hp m) i⊆W ∧
        T.carrier∩W=A.carrier∩W

end RauzyN4.OriginalTwoSidedGoal
