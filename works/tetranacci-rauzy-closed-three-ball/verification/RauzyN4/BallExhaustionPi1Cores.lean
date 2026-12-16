import RauzyN4.FrozenGeometricEngulfingGoal

/-! A real compact-cofinal ball exhaustion supplies actual connected
compact pi1-cores around every compact subset. No Brown monotone-union
homeomorphism or manifold completion is assumed or asserted. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.BallExhaustionPi1Cores
open R148ActualSphereCompactification SphericalCoreDomains GeometricEngulfingGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {O:Set SphereThree}{p:SphereThree}

def image (e:OriginalBallExhaustion O p)(n:ℕ):Set SphereThree:=chartMap p '' e.ball n

theorem image_mono (e:OriginalBallExhaustion O p):Monotone (image e):=
  monotone_nat_of_le_succ (fun n=>(e.nested n).trans interior_subset)

theorem interiors_cover (e:OriginalBallExhaustion O p):⋃n,interior (image e n)=O:=by
  apply Subset.antisymm (iUnion_subset (fun n=>interior_subset.trans (e.inside n)))
  intro x hx
  obtain ⟨n,hn⟩:=e.cofinal {x} isCompact_singleton (singleton_subset_iff.mpr hx)
  exact mem_iUnion.mpr ⟨n,hn (mem_singleton x)⟩

theorem balls_cover (e:OriginalBallExhaustion O p):⋃n,image e n=O:=by
  apply Subset.antisymm (iUnion_subset e.inside)
  exact (interiors_cover e).symm.subset.trans (iUnion_mono (fun _=>interior_subset))

theorem original_loop_nullhomotopic (e:OriginalBallExhaustion O p)(b:O)(a:Path b b):
    a.Homotopic (Path.refl b):=by
  let f:unitInterval→SphereThree:=fun t=>(a t).val
  have hf:Continuous f:=continuous_subtype_val.comp a.continuous
  have hKO:range f⊆O:=by rintro x ⟨t,rfl⟩;exact (a t).property
  obtain ⟨n,hn⟩:=e.cofinal (range f) (isCompact_range hf) hKO
  let B:=image e n
  have ha:∀t,(a t).val∈B:=fun t=>interior_subset (hn ⟨t,rfl⟩)
  have hb:b.val∈B:=by simpa only [a.source] using ha 0
  let q:Path (⟨b.val,hb⟩:B) ⟨b.val,hb⟩:={
    toFun:=fun t=>⟨(a t).val,ha t⟩
    continuous_toFun:=(continuous_subtype_val.comp a.continuous).subtype_mk _
    source':=Subtype.ext (congrArg (fun z:O=>z.val) a.source)
    target':=Subtype.ext (congrArg (fun z:O=>z.val) a.target) }
  letI:SimplyConnectedSpace B:=OriginalBallConfinement.simply_connected_chart_ball (e.ball n) (e.pl n)
  have hq:q.Homotopic (Path.refl (⟨b.val,hb⟩:B)):=SimplyConnectedSpace.paths_homotopic _ _
  exact hq.map (ContinuousMap.inclusion (e.inside n))

theorem original_simplyConnected (hO:ControlledDomain O)(e:OriginalBallExhaustion O p):
    SimplyConnectedSpace O:=by
  apply simply_connected_iff_loops_nullhomotopic.mpr
  exact ⟨isPathConnected_iff_pathConnectedSpace.mp hO.path_connected,original_loop_nullhomotopic e⟩

def inclusion (e:OriginalBallExhaustion O p)(n:ℕ):C(image e n,O):=ContinuousMap.inclusion (e.inside n)

theorem inclusion_pi1_bijective (hO:ControlledDomain O)(e:OriginalBallExhaustion O p)
    (n:ℕ)(b:image e n):Function.Bijective (FundamentalGroup.map (inclusion e n) b):=by
  letI:SimplyConnectedSpace O:=original_simplyConnected hO e
  letI:SimplyConnectedSpace (image e n):=
    OriginalBallConfinement.simply_connected_chart_ball (e.ball n) (e.pl n)
  constructor
  · intro x y _;exact Subsingleton.elim x y
  · intro g;exact ⟨1,Subsingleton.elim _ _⟩

theorem actual_cofinal_connected_ball_pi1_cores (hO:ControlledDomain O)
    (e:OriginalBallExhaustion O p)(K:Set SphereThree)(hK:IsCompact K)(hKO:K⊆O):
    ∃B:Set stablePlane,IsCompact B ∧ IsPLBall 3 (planeEuclideanHomeomorph '' B) ∧
      IsConnected (chartMap p '' B) ∧ K⊆interior (chartMap p '' B) ∧
      ∃hBO:chartMap p '' B⊆O,∀b:chartMap p '' B,
        Function.Bijective (FundamentalGroup.map (ContinuousMap.inclusion hBO) b):=by
  obtain ⟨n,hn⟩:=e.cofinal K hK hKO
  letI:SimplyConnectedSpace (image e n):=
    OriginalBallConfinement.simply_connected_chart_ball (e.ball n) (e.pl n)
  have hc:IsConnected (image e n):=isConnected_iff_connectedSpace.mpr inferInstance
  exact ⟨e.ball n,e.compact n,e.pl n,hc,
    hn,e.inside n,inclusion_pi1_bijective hO e n⟩

end RauzyN4.BallExhaustionPi1Cores
