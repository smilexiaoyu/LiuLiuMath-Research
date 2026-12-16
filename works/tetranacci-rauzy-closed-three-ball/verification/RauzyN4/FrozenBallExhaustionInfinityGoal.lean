import RauzyN4.FrozenGeometricEngulfingGoal

/-! Frozen original compact-obstacle quantifiers. The outer compact set
is chosen BEFORE all basepoints and loops. The map is the literal inclusion
of O minus L into O minus K. This is not a completion theorem. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.BallInfinityGoal
open SphericalCoreDomains GeometricEngulfingGoal
set_option autoImplicit false
set_option Elab.async false

def outsideInclusion (O K L:Set SphereThree)(hKL:K⊆interior L):
    C(↥(O∩Lᶜ),↥(O∩Kᶜ)):=
  ContinuousMap.inclusion (fun x hx=>⟨hx.1,fun hk=>hx.2 (interior_subset (hKL hk))⟩)

def OriginalOneConnectedAtInfinity (O:Set SphereThree):Prop:=
  ∀K:Set SphereThree,IsCompact K → K⊆O →
    ∃L:Set SphereThree,IsCompact L ∧ L⊆O ∧
      ∃hKL:K⊆interior L,∀b:↥(O∩Lᶜ),∀g:FundamentalGroup ↥(O∩Lᶜ) b,
        FundamentalGroup.map (outsideInclusion O K L hKL) b g=1

def FrozenBallExhaustionInfinity:Prop:=
  ∀(O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O),
    OriginalBallExhaustion O p → OriginalOneConnectedAtInfinity O

end RauzyN4.BallInfinityGoal
