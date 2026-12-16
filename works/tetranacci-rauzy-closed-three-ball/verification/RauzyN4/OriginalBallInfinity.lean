import RauzyN4.OriginalBallExterior
import RauzyN4.FrozenBallExhaustionInfinityGoal

/-! Actual cofinal ball exteriors have trivial based pi1 inside the SAME
original domain. This supplies the exact compact-obstacle order at infinity:
K first, one L next, then every basepoint and every loop. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalBallInfinity
open R148ActualSphereCompactification SphericalCoreDomains GeometricEngulfingGoal
open BallExhaustionPi1Cores BallInfinityGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem actual_compact_obstacle_zero_maps (O:Set SphereThree)(hO:ControlledDomain O)
    (p:SphereThree)(hp:p∉O)(e:OriginalBallExhaustion O p):OriginalOneConnectedAtInfinity O:=by
  letI:SimplyConnectedSpace O:=original_simplyConnected hO e
  intro K hK hKO
  obtain ⟨n,hn⟩:=e.cofinal K hK hKO
  let L:Set SphereThree:=image e n
  refine ⟨L,(e.compact n).image (chartMap p).continuous,e.inside n,hn,?_⟩
  intro b g
  let V:Set SphereThree:=O∩(interior L)ᶜ
  let j:C(↥(O∩Lᶜ),V):=ContinuousMap.inclusion
    (fun x hx=>⟨hx.1,fun hi=>hx.2 (interior_subset hi)⟩)
  let k:C(V,↥(O∩Kᶜ)):=ContinuousMap.inclusion
    (fun x hx=>⟨hx.1,fun hk=>hx.2 (hn hk)⟩)
  letI:Subsingleton (FundamentalGroup V (j b)):=
    OriginalBallExterior.original_exterior_group_trivial O hO p hp (e.ball n) (e.pl n) (e.inside n) (j b)
  have hg:FundamentalGroup.map j b g=1:=Subsingleton.elim _ _
  have ht:FundamentalGroup.map (outsideInclusion O K L hn) b g=
      FundamentalGroup.map k (j b) (FundamentalGroup.map j b g):=by
    induction g using Path.Homotopic.Quotient.ind with
    | mk q=>rfl
  rw [ht,hg,map_one]

theorem original_frozen_infinity_goal:FrozenBallExhaustionInfinity:=
  actual_compact_obstacle_zero_maps

theorem actual_compact_obstacle_homotopies (O:Set SphereThree)(hO:ControlledDomain O)
    (p:SphereThree)(hp:p∉O)(e:OriginalBallExhaustion O p)
    (K:Set SphereThree)(hK:IsCompact K)(hKO:K⊆O):
    ∃L:Set SphereThree,IsCompact L ∧ L⊆O ∧
      ∃hKL:K⊆interior L,∀b:↥(O∩Lᶜ),∀a:Path b b,
        (a.map (outsideInclusion O K L hKL).continuous).Homotopic
          (Path.refl (outsideInclusion O K L hKL b)):=by
  obtain ⟨L,hLc,hLO,hKL,hzero⟩:=actual_compact_obstacle_zero_maps O hO p hp e K hK hKO
  refine ⟨L,hLc,hLO,hKL,?_⟩
  intro b a
  exact Path.Homotopic.Quotient.eq.mp (hzero b (Path.Homotopic.Quotient.mk a))

end RauzyN4.OriginalBallInfinity
