import RauzyN4.FrozenCompletionEndGoal

/-! Original-object goal. A compact completion and disjoint open end cover of
an ALREADY FIXED captured domain U are explicit inputs. The smaller actual
capture, its index, generator core and entire terminal forest are outputs.
No completion existence, collar, disk filling, or tameness is assumed proved. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
namespace RauzyN4.OriginalEndCaptureGoal
open CompletionGluing RelativeSurfaceGeometry GeneratorTerminalForestGoal
open GlobalPairEmbedding GlobalSafeRemainder GlobalLocalCapture
set_option autoImplicit false
set_option Elab.async false

def OriginalEndCaptureGoal : Prop :=
  ∀ (central : Z4), IsA3 central → ∀ (inside : Bool)
    (p : stablePlane), p ∈ frontier (planeTranslate central) →
    ∀ (U : Set stablePlane), U ⊆ side central inside →
    ∀ (r : ℝ), 0 < r → side central inside ∩ Metric.ball p r ⊆ U →
    ∀ (c : Completion ↥U) (ι : Type) (V : ι → Set c.Carrier),
      (∀ i, IsOpen (V i)) → Pairwise (fun i j => Disjoint (V i) (V j)) →
      c.coreᶜ ⊆ ⋃ i, V i → ∀ ε : ℝ, 0 < ε →
    ∃ (q : ℕ) (A : Finset GCell) (a : stablePlane) (δ : ℝ),
      0 < δ ∧ (∀ d ∈ A, GlobalStops q d) ∧
      ∃ ha : a ∈ interior (carrier A),
        side central inside ∩ Metric.ball p δ ⊆
          pathComponentIn (interior (carrier A)) a ∧
        pathComponentIn (interior (carrier A)) a ⊆
          side central inside ∩ Metric.ball p ε ∧
        ∃ hsub : pathComponentIn (interior (carrier A)) a ⊆ U,
          ∃ i : ι,
            (∀ x : ↥(pathComponentIn (interior (carrier A)) a),
              c.inclusion (Set.inclusion hsub x) ∈ V i) ∧
            ∃ C : GeneratorCore (pathComponentIn (interior (carrier A)) a)
                ⟨a, mem_pathComponentIn_self ha⟩,
              ∀ x : C.complex.space, GeneratorTerminalOutput C x

end RauzyN4.OriginalEndCaptureGoal
