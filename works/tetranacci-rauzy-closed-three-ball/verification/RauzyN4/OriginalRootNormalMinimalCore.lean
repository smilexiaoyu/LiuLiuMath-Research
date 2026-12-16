import RauzyN4.RootNormalCoreState
import RauzyN4.OriginalOuterFilledSaturated

/-!
Choose a least-cost actual root-normal state, then apply the already paid
original outer saturation to that state.  The same subgroup is enlarged
by its literal image.  Cost does not increase, so the saturated state is
still least-cost.  The inner-compression theorem is a separate consumer.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalRootNormalMinimalCore

open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalIncompressibleEndSurfaces
open OriginalLayerPolyhedron OriginalRelativeLayerSource OriginalClosedSideGeometry
open OriginalSphereConfinementGoal OriginalNormalOuterFilledCore
open MixedCoreGoal RootNormalCoreState

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
local instance : DecidableEq R3Coordinates := Classical.decEq _

/-- Every field concerns the same resulting core.  Its normal subgroup
is stored in the same state as its filling, protected root and germ. -/
structure Result (O : Set SphereThree) (hO : ControlledDomain O)
    (p : SphereThree) (hp : p ∉ O) (n : ℕ) (i : Index O)
    (b : surface (sequence O hO p hp n) i) where
  coordinateBase : rootCoordinates (sequence O hO p hp n) i
  base_image : coordinateRootMap (sequence O hO p hp n) i coordinateBase = b
  referenceStage : ℕ
  reference_late : n < referenceStage
  supportStage : ℕ
  support_ge : referenceStage ≤ supportStage
  state : State p (endCoordinates (sequence O hO p hp n) i)
    (rootCoordinates (sequence O hO p hp n) i)
    (coordinateCarrier (sequence O hO p hp n)
      (sequence O hO p hp referenceStage) i) coordinateBase
  minimal : Minimal state
  outer : OuterIncompressible (by simp [R3Coordinates]) state.core
  support : state.core.carrier ⊆ coordinateCarrier
    (sequence O hO p hp n) (sequence O hO p hp supportStage) i
  saturated : RelativeCavityHull.filled
    (coordinateCarrier (sequence O hO p hp n)
      (sequence O hO p hp supportStage) i) state.core.carrier = state.core.carrier

variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}
  {hp : p ∉ O} {n : ℕ} {i : Index O}
  {b : surface (sequence O hO p hp n) i}

/-- The candidate family is nonempty by the supplied already produced
original core.  The later capture, saturation and new core are outputs. -/
theorem exists_result
    (d : OriginalNormalOuterFilledCore.Result O hO p hp n i b)
    (hfill : TailSphereFilling O hO p (sequence O hO p hp n)) :
    Nonempty (Result O hO p hp n i b) := by
  obtain ⟨x, rfl⟩ := (coordinateRootHomeomorph (sequence O hO p hp n) i).surjective b
  obtain ⟨s, hmin⟩ := d.exists_minimal_root_normal_state
  obtain ⟨V, hV, hSV, hg⟩ := s.germ
  obtain ⟨k, A, hnk, _hnk, hA, houter, hcost, hsupport, hAfilling, hsat⟩ :=
    OriginalOuterFilledSaturated.exists_outer_filled_saturated
      O hO p hp n d.sourceStage d.source_late i hfill
      s.core s.connected s.root_protected V hV hSV hg
  let t : State p (endCoordinates (sequence O hO p hp n) i)
      (rootCoordinates (sequence O hO p hp n) i)
      (coordinateCarrier (sequence O hO p hp n)
        (sequence O hO p hp d.sourceStage) i) x := {
    core := A
    connected := hA.connected
    root_protected := hA.root_protected
    root_inside := s.root_inside.trans hA.subset
    normalData := s.normalData.enlarge hA.subset A.inside
    filling := hAfilling
    germ := compose_germs hA.germ s.germ
  }
  have htmin : Minimal t := by
    intro u
    exact hcost.trans (hmin u)
  exact ⟨{
    coordinateBase := x
    base_image := rfl
    referenceStage := d.sourceStage
    reference_late := d.source_late
    supportStage := k
    support_ge := hnk
    state := t
    minimal := htmin
    outer := houter
    support := hsupport
    saturated := hsat
  }⟩

/-- Original normal generation and the initial core are produced before
minimization; only the actual earlier-tail filling is used internally. -/
theorem all_original_after
    (O : Set SphereThree) (hO : ControlledDomain O) (p : SphereThree) (hp : p ∉ O)
    (m : ℕ) :
    ∃ N : ℕ, m < N ∧ ∀ n : ℕ, N ≤ n →
      TailSphereFilling O hO p (sequence O hO p hp n) →
      ∀ i : Index O, ∀ b : surface (sequence O hO p hp n) i,
        Nonempty (Result O hO p hp n i b) := by
  obtain ⟨N, hmN, hN⟩ := OriginalNormalOuterFilledCore.all_original_after O hO p hp m
  refine ⟨N, hmN, ?_⟩
  intro n hn hfill i b
  obtain ⟨d⟩ := hN n hn hfill i b
  exact exists_result d hfill

end RauzyN4.OriginalRootNormalMinimalCore
