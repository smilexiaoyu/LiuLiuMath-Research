import RauzyN4.OriginalCleanEndCoresCertified

/-! Frozen original closed-end target. The final map must be the literal
inclusion of an original compact PL interlayer into its original closed
end branch, at EVERY source basepoint. A single later index handles all ends. -/
noncomputable section
open Set Topology
open DifferentialGeometry.Topology
namespace RauzyN4.OriginalEndPi1Goal
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalIncompressibleEndSurfaces
open OriginalCompactLayer OriginalLayerMaps
set_option autoImplicit false
set_option Elab.async false

def LayerCapture {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}
    (C D:EndSurfaceCore O hO p)(i:Index O) : Prop:=
  ∀x:carrier C D i,Function.Surjective (FundamentalGroup.map (layerToBranch C D i) x)

def FrozenOriginalClosedEndFiniteGeneration : Prop:=
  ∀(O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O)
    (C:EndSurfaceCore O hO p)(i:Index O)(x:closedEndBranch C i),
      Group.FG (FundamentalGroup (closedEndBranch C i) x)

def FrozenOriginalUniformEndLayerCapture : Prop:=
  ∀(O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O)(m:ℕ),
    ∃n:ℕ,m<n ∧ ∀k:ℕ,n≤k → ∀i:Index O,
      LayerCapture (sequence O hO p hp m) (sequence O hO p hp k) i

def FrozenOriginalCapturedCleanExhaustion : Prop:=
  ∀(O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O),
    ∃a:ℕ→ℕ,a 0=0 ∧ StrictMono a ∧
      ∀n:ℕ,∀i:Index O,
        LayerCapture (OriginalCleanEndExhaustion.cleanSequence O hO p hp (a n))
          (OriginalCleanEndExhaustion.cleanSequence O hO p hp (a (n+1))) i

end RauzyN4.OriginalEndPi1Goal
