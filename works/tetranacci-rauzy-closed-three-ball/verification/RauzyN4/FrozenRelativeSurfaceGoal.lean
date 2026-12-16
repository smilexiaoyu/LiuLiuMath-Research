import RauzyN4.FinitePresentationLift
import DifferentialGeometry.Topology.PiecewiseLinear.SeparatingSurface

/-! This goal is compiled before the isolated pinned proof bundle is imported.
It uses the existing n4 sets, old PL carriers and literal inclusion maps.
No RelativeSystem, PlaneSeparator or SupportedIn wrapper occurs in its type. -/

noncomputable section
open Set Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4
open OrdinaryPLCore GlobalPairEmbedding GlobalSafeRemainder GlobalLocalCapture
set_option autoImplicit false

/-- Frozen original-object target for independent consumption of the checkpoint. -/
def FrozenRelativeSurfaceGoal : Prop :=
  ∀ (central : Z4), IsA3 central → ∀ (inside : Bool)
    (p : stablePlane), p ∈ frontier (planeTranslate central) →
    ∀ (ε : ℝ), 0 < ε →
    ∃ (q : ℕ) (A : Finset GCell) (a : stablePlane) (δ : ℝ),
      0 < δ ∧ (∀ c ∈ A, GlobalStops q c) ∧
      ∃ ha : a ∈ interior (carrier A),
        side central inside ∩ Metric.ball p δ ⊆
          pathComponentIn (interior (carrier A)) a ∧
        pathComponentIn (interior (carrier A)) a ⊆
          side central inside ∩ Metric.ball p ε ∧
        let U : Set stablePlane := pathComponentIn (interior (carrier A)) a
        ∃ (N L : Geometry.SimplicialComplex ℝ R3Coordinates),
          N.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 N ∧
          IsCompact (plCarrier N) ∧ IsConnected (plCarrier N) ∧
          L.faces.Finite ∧ IsCombinatorialManifold 2 L ∧
          IsCompact (plCarrier L) ∧ IsConnected (plCarrier L) ∧
          ∃ (hNU : plCarrier N ⊆ U) (haN : a ∈ plCarrier N)
            (hLV : plCarrier L ⊆ U \ plCarrier N),
            Function.Surjective (FundamentalGroup.map
              (⟨Set.inclusion hNU,continuous_inclusion hNU⟩ : C(↥(plCarrier N),↥U))
                ⟨a,haN⟩) ∧
            Separates (plCarrier L) (plCarrier N) {p} ∧
            (∀ x : ↥(plCarrier L), Function.Injective (FundamentalGroup.map
              (⟨Set.inclusion hLV,continuous_inclusion hLV⟩ :
                C(↥(plCarrier L),↥(U \ plCarrier N))) x)) ∧
            ∃ (E : TerminalShellExhaustion.Exhaustion U) (k : ℕ),
              ∀ j : ℕ, k ≤ j →
              ∃ (hNj : plCarrier N ⊆ interior (E.carrier j))
                (hLj : plCarrier L ⊆ interior (E.carrier j) \ plCarrier N)
                (hjU : interior (E.carrier j) ⊆ U),
                Function.Surjective (FundamentalGroup.map
                  (⟨Set.inclusion hjU,continuous_inclusion hjU⟩ :
                    C(↥(interior (E.carrier j)),↥U)) ⟨a,hNj haN⟩) ∧
                ∀ x : ↥(plCarrier L), Function.Injective (FundamentalGroup.map
                  (⟨Set.inclusion hLj,continuous_inclusion hLj⟩ :
                    C(↥(plCarrier L),↥(interior (E.carrier j) \ plCarrier N))) x)

end RauzyN4
#print axioms RauzyN4.FrozenRelativeSurfaceGoal
