import RauzyN4.GeometricCapLeafAlternatives

/-! Canonical unconditional GEOMETRIC split for actual terminal leaves.
There is no leftover Subsingleton-pi1 disjunct without geometric output.
Neither alternative is silently labelled a manifold completion. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalGeometricEndAlternativeCertified
open R148ActualSphereCompactification SphericalCoreDomains FiniteCapDecomposition
open OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion OriginalSphereConfinementGoal
open OriginalLateLayerFillingGoal OriginalCleanEndExhaustion
open GeometricEngulfingGoal OriginalGeometricEngulfingCertified BallInfinityGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
local instance : DecidableEq R3Coordinates:=Classical.decEq _

theorem original_frozen_geometric_dichotomy:FrozenOriginalEngulfingDichotomy:=
  original_frozen_dichotomy

theorem original_frozen_terminal_geometry:FrozenOriginalTerminalGeometricAlternative:=
  original_frozen_terminal_alternative

theorem original_frozen_ball_infinity:FrozenBallExhaustionInfinity:=
  OriginalBallInfinity.original_frozen_infinity_goal

theorem original_terminal_total_geometry (O:Set SphereThree)(hO:ControlledDomain O)
    (p:SphereThree)(hp:p∉O)(hSF:ChartwiseSphereFilling O):
    (∃e:OriginalBallExhaustion O p,SimplyConnectedSpace O ∧ OriginalOneConnectedAtInfinity O) ∨
    (∃N:ℕ,PersistentBallObstruction O hO p hp N ∧
      ∀m:ℕ,N ≤ m → TailSphereFilling O hO p (cleanSequence O hO p hp m) ∧
        ∀n:ℕ,m < n → LayerSphereFilling
          (cleanSequence O hO p hp m) (cleanSequence O hO p hp n)):=by
  rcases original_frozen_dichotomy O hO p hp with he|ha
  · obtain ⟨e⟩:=he
    exact Or.inl ⟨e,BallExhaustionPi1Cores.original_simplyConnected hO e,
      OriginalBallInfinity.actual_compact_obstacle_zero_maps O hO p hp e⟩
  · obtain ⟨N,hno,hconf⟩:=ha
    refine Or.inr ⟨N,hno,?_⟩
    intro m hm
    have hf:=OriginalTerminalTailFilling.tail_filling_of_confined O hO p hp hSF _ (hconf m hm)
    have hc:=CleanTerminalTailFilling.filling_clean O hO p hp _ hf
    exact ⟨hc,fun n _=>OriginalLayerSphereFilling.layer_filling_of_earlier_tail _ _ hp hc⟩

/-- Actual original n4 invocation. The cap-tree producer pays each leaf's
sphere-filling condition and every selected pole; the caller supplies none. -/
theorem actual_n4_component_geometric_alternative
    (q:ℕ)(A:Finset GlobalPairEmbedding.GCell)(hA:∀c∈A,GlobalPairEmbedding.GlobalStops q c)
    (x:stablePlane)(hx:x∈interior (GlobalSafeRemainder.carrier A)):
    let U:=planeToSphere '' pathComponentIn (interior (GlobalSafeRemainder.carrier A)) x
    ∃(t:CapTree U)(hp:Uᶜ.Nonempty)(N:ℕ),
      ∀i:Fin t.leaves.length,GeometricCapLeafAlternatives.LeafGeometry t hp i N:=
  GeometricCapLeafAlternatives.actual_n4_cap_tree_geometric_alternative q A hA x hx

end RauzyN4.OriginalGeometricEndAlternativeCertified
