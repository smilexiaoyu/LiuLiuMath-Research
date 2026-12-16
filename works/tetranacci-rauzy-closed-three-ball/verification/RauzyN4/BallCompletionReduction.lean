import RauzyN4.OriginalBallUnionCertified

/-! Remove the solved ball-exhaustion branch from the ultimate obligation.
Only the persistent unengulfable terminal domains remain. The equivalence
is a reduction, not a proof of full TerminalCompletion or the n4 ball. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.BallCompletionReduction
open SphericalCoreDomains R148ActualSphereCompactification FiniteCapDecomposition
open CompletionBoundaryCharts CapTreeCompletion GeometricEngulfingGoal
open OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion OriginalCleanEndExhaustion
open OriginalSphereConfinementGoal OriginalLateLayerFillingGoal CapLeafTailConfinement
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
local instance : DecidableEq R3Coordinates:=Classical.decEq _

def ObstructedTerminalCompletion:Prop:=
  ∀(O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O),
    ChartwiseSphereFilling O → ¬BallEngulfing O p → HasBoundaryCompletion O

theorem terminalCompletion_iff_obstructed:TerminalCompletion↔ObstructedTerminalCompletion:=by
  constructor
  · intro h O hO p hp hSF _
    exact h O hO ⟨p,hp⟩ hSF
  · intro h O hO hproper hSF
    obtain ⟨p,hp⟩:=hproper
    by_cases he:BallEngulfing O p
    · exact OriginalBallUnionCertified.original_frozen_boundary_completion O hO p hp
        (OriginalEngulfingExhaustion.exhaustion O hO p hp he)
    · exact h O hO p hp hSF he

variable {O:Set SphereThree}

def CompletedLeafAlternative (t:CapTree O)(hp:Oᶜ.Nonempty)(i:Fin t.leaves.length)(N:ℕ):Prop:=
  HasBoundaryCompletion (leafDomain t i) ∨
    (PersistentBallObstruction (leafDomain t i) (leafControl t i) (leafPole t hp i)
      (leafPole_outside t hp i) N ∧
      ∀m:ℕ,N ≤ m → TailSphereFilling (leafDomain t i) (leafControl t i) (leafPole t hp i)
        (cleanSequence (leafDomain t i) (leafControl t i) (leafPole t hp i) (leafPole_outside t hp i) m) ∧
      ∀n:ℕ,m < n → LayerSphereFilling
        (cleanSequence (leafDomain t i) (leafControl t i) (leafPole t hp i) (leafPole_outside t hp i) m)
        (cleanSequence (leafDomain t i) (leafControl t i) (leafPole t hp i) (leafPole_outside t hp i) n))

theorem complete_all_ball_leaves (t:CapTree O)(hp:Oᶜ.Nonempty):
    ∃N:ℕ,∀i:Fin t.leaves.length,CompletedLeafAlternative t hp i N:=by
  obtain ⟨N,hN⟩:=GeometricCapLeafAlternatives.one_stage_for_all_actual_leaves t hp
  refine ⟨N,?_⟩
  intro i
  rcases hN i with ⟨e,_,_⟩|ho
  · exact Or.inl (OriginalBallUnionCertified.original_frozen_boundary_completion
      (leafDomain t i) (leafControl t i) (leafPole t hp i) (leafPole_outside t hp i) e)
  · exact Or.inr ho

theorem actual_n4_completed_or_obstructed_leaves
    (q:ℕ)(A:Finset GlobalPairEmbedding.GCell)(hA:∀c∈A,GlobalPairEmbedding.GlobalStops q c)
    (x:stablePlane)(hx:x∈interior (GlobalSafeRemainder.carrier A)):
    let U:=planeToSphere '' pathComponentIn (interior (GlobalSafeRemainder.carrier A)) x
    ∃(t:CapTree U)(hp:Uᶜ.Nonempty)(N:ℕ),
      ∀i:Fin t.leaves.length,CompletedLeafAlternative t hp i N:=by
  let U:=planeToSphere '' pathComponentIn (interior (GlobalSafeRemainder.carrier A)) x
  obtain ⟨t⟩:=exists_finite_cap_tree U (actual_component_controlled q A hA x hx)
  have hp:Uᶜ.Nonempty:=by
    refine ⟨infinity,?_⟩
    rintro ⟨y,_,he⟩
    exact planeToSphere_ne_infinity y he
  obtain ⟨N,hN⟩:=complete_all_ball_leaves t hp
  exact ⟨t,hp,N,hN⟩

theorem original_component_completion_of_obstructed_case
    (h:ObstructedTerminalCompletion)(q:ℕ)(A:Finset GlobalPairEmbedding.GCell)
    (hA:∀c∈A,GlobalPairEmbedding.GlobalStops q c)(x:stablePlane)
    (hx:x∈interior (GlobalSafeRemainder.carrier A)):
    HasBoundaryCompletion (pathComponentIn (interior (GlobalSafeRemainder.carrier A)) x):=
  actual_component_boundaryCompletion (terminalCompletion_iff_obstructed.mpr h) q A hA x hx

end RauzyN4.BallCompletionReduction
