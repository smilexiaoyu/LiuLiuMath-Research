import RauzyN4.FrozenGeometricEngulfingGoal

/-! Weak ball engulfing is strengthened to interior engulfing by first
using an already proved actual compact PL-core neighborhood. Then a
strictly nested, compact-cofinal sequence of ORIGINAL PL balls is produced. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalEngulfingExhaustion
open R148ActualSphereCompactification SphericalCoreDomains OriginalPLSurfaceCore
open OriginalSurfaceCoreExhaustion GeometricEngulfingGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

structure BallIn (O:Set SphereThree)(p:SphereThree) where
  carrier:Set stablePlane
  compact:IsCompact carrier
  pl:IsPLBall 3 (planeEuclideanHomeomorph '' carrier)
  inside:chartMap p '' carrier⊆O

def BallIn.image {O:Set SphereThree}{p:SphereThree}(B:BallIn O p):Set SphereThree:=
  chartMap p '' B.carrier

theorem BallIn.image_compact {O:Set SphereThree}{p:SphereThree}(B:BallIn O p):IsCompact B.image:=
  B.compact.image (chartMap p).continuous

local instance : LocallyPathConnectedSpace SphereThree:=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
variable (O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O)
include hO hp

theorem interior_ball_of_engulfing (h:BallEngulfing O p)(K:Set SphereThree)
    (hK:IsCompact K)(hKO:K⊆O):∃B:BallIn O p,K⊆interior B.image:=by
  obtain ⟨C,hC⟩:=exists_cofinal_end_surface_core O hO p hp K hK hKO
  obtain ⟨B,hBc,hB,hCB,hBO⟩:=h C.carrier (core_compact C) C.inside
  exact ⟨⟨B,hBc,hB,hBO⟩,hC.trans (interior_mono hCB)⟩

def chooseBall (h:BallEngulfing O p)(K:Set SphereThree)(hK:IsCompact K)(hKO:K⊆O):BallIn O p:=
  Classical.choose (interior_ball_of_engulfing O hO p hp h K hK hKO)

theorem chooseBall_contains (h:BallEngulfing O p)(K:Set SphereThree)(hK:IsCompact K)(hKO:K⊆O):
    K⊆interior (chooseBall O hO p hp h K hK hKO).image:=
  Classical.choose_spec (interior_ball_of_engulfing O hO p hp h K hK hKO)

def nextBall (h:BallEngulfing O p)(n:ℕ)(B:BallIn O p):BallIn O p:=
  chooseBall O hO p hp h (B.image∪OriginalEndThreads.compactSequence O hO.open_domain n)
    (B.image_compact.union (OriginalEndThreads.compactSequence_compact O hO.open_domain n))
    (union_subset B.inside (OriginalEndThreads.compactSequence_inside O hO.open_domain n))

theorem nextBall_contains (h:BallEngulfing O p)(n:ℕ)(B:BallIn O p):
    B.image∪OriginalEndThreads.compactSequence O hO.open_domain n⊆
      interior (nextBall O hO p hp h n B).image:=
  chooseBall_contains O hO p hp h _
    (B.image_compact.union (OriginalEndThreads.compactSequence_compact O hO.open_domain n))
    (union_subset B.inside (OriginalEndThreads.compactSequence_inside O hO.open_domain n))

def balls (h:BallEngulfing O p):ℕ→BallIn O p:=
  Nat.rec (chooseBall O hO p hp h ∅ isCompact_empty (empty_subset O))
    (fun n B=>nextBall O hO p hp h n B)

theorem balls_nested (h:BallEngulfing O p)(n:ℕ):
    (balls O hO p hp h n).image⊆interior (balls O hO p hp h (n+1)).image:=
  subset_union_left.trans (nextBall_contains O hO p hp h n (balls O hO p hp h n))

theorem balls_compact_cofinal (h:BallEngulfing O p)(K:Set SphereThree)
    (hK:IsCompact K)(hKO:K⊆O):∃n,K⊆interior (balls O hO p hp h n).image:=by
  obtain ⟨n,hn⟩:=OriginalEndThreads.compactSequence_cofinal O hO.open_domain K hK hKO
  exact ⟨n+1,hn.trans (subset_union_right.trans (nextBall_contains O hO p hp h n (balls O hO p hp h n)))⟩

def exhaustion (h:BallEngulfing O p):OriginalBallExhaustion O p where
  ball n:=(balls O hO p hp h n).carrier
  compact n:=(balls O hO p hp h n).compact
  pl n:=(balls O hO p hp h n).pl
  inside n:=(balls O hO p hp h n).inside
  nested:=balls_nested O hO p hp h
  cofinal:=balls_compact_cofinal O hO p hp h

theorem engulfing_iff_ball_exhaustion :
    BallEngulfing O p ↔ Nonempty (OriginalBallExhaustion O p):=by
  constructor
  · intro h;exact ⟨exhaustion O hO p hp h⟩
  · rintro ⟨e⟩ K hK hKO
    obtain ⟨n,hn⟩:=e.cofinal K hK hKO
    exact ⟨e.ball n,e.compact n,e.pl n,hn.trans interior_subset,e.inside n⟩

end RauzyN4.OriginalEngulfingExhaustion
