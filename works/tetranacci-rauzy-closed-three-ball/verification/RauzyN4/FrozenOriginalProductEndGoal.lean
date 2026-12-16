import RauzyN4.OriginalEndUniqueness
import RauzyN4.EndInclusionFactorization

/-! Frozen original-target statement. The completion and genuine product
coordinates are visible hypotheses. The small actual capture, unique end
index, whole forest, and factorization of the literal inclusion are outputs. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
namespace RauzyN4.OriginalProductEndGoal
open CompletionGluing RelativeSurfaceGeometry GeneratorTerminalForestGoal
open GlobalPairEmbedding GlobalSafeRemainder GlobalLocalCapture
open OriginalEndUniqueness EndInclusionFactorization
set_option autoImplicit false
set_option Elab.async false

def OriginalProductEndFactorizationGoal : Prop :=
  ∀ (central : Z4), IsA3 central → ∀ (inside : Bool)
    (p : stablePlane), p ∈ frontier (planeTranslate central) →
    ∀ (U : Set stablePlane), U ⊆ side central inside →
    ∀ (r : ℝ), 0 < r → side central inside ∩ Metric.ball p r ⊆ U →
    ∀ (c : Completion ↥U) (ι : Type) (V : ι → Set c.Carrier),
      (∀ i, IsOpen (V i)) → Pairwise (fun i j => Disjoint (V i) (V j)) →
      c.coreᶜ ⊆ ⋃ i, V i →
    ∀ (S : ι → Type) [∀ i, TopologicalSpace (S i)]
      (e : ∀ i, ↥(c.inclusion ⁻¹' V i) ≃ₜ (ℝ × S i)) (ε : ℝ), 0 < ε →
    ∃ (q : ℕ) (A : Finset GCell) (a : stablePlane) (δ : ℝ),
      0 < δ ∧ (∀ d ∈ A, GlobalStops q d) ∧
      ∃ ha : a ∈ interior (carrier A),
        side central inside ∩ Metric.ball p δ ⊆
          pathComponentIn (interior (carrier A)) a ∧
        pathComponentIn (interior (carrier A)) a ⊆
          side central inside ∩ Metric.ball p ε ∧
        ∃ hsub : pathComponentIn (interior (carrier A)) a ⊆ U,
          ∃ i : ι, ∃ hi : ∀ x : ↥(pathComponentIn (interior (carrier A)) a),
            c.inclusion (Set.inclusion hsub x) ∈ V i,
            (∀ j, CapturesAt U p c (V j) → j = i) ∧
            (∃ C : GeneratorCore (pathComponentIn (interior (carrier A)) a)
                ⟨a, mem_pathComponentIn_self ha⟩,
              ∀ x : C.complex.space, GeneratorTerminalOutput C x) ∧
            ∀ b : ↥(pathComponentIn (interior (carrier A)) a),
              ∃ ψ : FundamentalGroup (S i) (e i (liftToEnd hsub c (V i) hi b)).2 →*
                  FundamentalGroup ↥U (Set.inclusion hsub b),
                ψ.comp (FundamentalGroup.map
                  (ContinuousMap.snd.comp ((⟨e i, (e i).continuous⟩ : C(_, ℝ × S i)).comp
                    (liftToEnd hsub c (V i) hi))) b) =
                  FundamentalGroup.map (localInclusion hsub) b

end RauzyN4.OriginalProductEndGoal
