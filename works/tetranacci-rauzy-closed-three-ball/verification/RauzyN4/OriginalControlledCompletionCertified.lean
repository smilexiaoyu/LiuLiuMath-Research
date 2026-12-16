import RauzyN4.OriginalTerminalCompletionCertified
import RauzyN4.IntrinsicInfinityCertified
import RauzyN4.CompletionRegluingCertified

/-! Consume the accepted terminal theorem on every actual leaf of the finite
cap tree, then uncap and reglue the same original controlled domain. -/
noncomputable section
open Set Function Topology
open scoped Classical Manifold
open DifferentialGeometry.Topology
namespace RauzyN4.OriginalControlledCompletionCertified
open CompletionGluing CompletionBoundaryCharts ActualCapCompletion GenuineCompletion
open R148ActualSphereCompactification SphericalCoreDomains FiniteCapDecomposition
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

/-- Actual leaf completions are uncapped and glued into the original root. -/
theorem cap_tree_reglue {O : Set SphereThree} (t : CapTree O)
    (hleaves : ∀ U ∈ t.leaves, HasBoundaryCompletion ↥U) : HasBoundaryCompletion ↥O := by
  induction t with
  | leaf U hU hn =>
    exact hleaves U (by simp [CapTree.leaves])
  | @node U hU c l r hl hr =>
    have hL : HasBoundaryCompletion ↥c.left := hl
      (fun V hV => hleaves V (List.mem_append.mpr (Or.inl hV)))
    have hR : HasBoundaryCompletion ↥c.right := hr
      (fun V hV => hleaves V (List.mem_append.mpr (Or.inr hV)))
    let D := chartMap c.pole '' c.ball
    have hD : IsClosed D := (c.compact_ball.image (chartMap c.pole).continuous).isClosed
    have hFr : frontier D ⊆ U := chart_cap_frontier U c.pole c.pole_outside
      c.ball c.compact_ball c.frontier_in_domain
    exact reglue_cap_completions U D hD hFr hL hR

/-- The original controlled completion statement, with no terminal premise. -/
theorem original_controlled_completion :
    ∀ O : Set SphereThree, ControlledDomain O → Oᶜ.Nonempty → HasBoundaryCompletion ↥O := by
  intro O hO hp
  obtain ⟨t⟩ := exists_finite_cap_tree O hO
  apply cap_tree_reglue t
  intro U hU
  have hv := t.leaf_domains U hU
  exact OriginalTerminalCompletionCertified.original_terminal_completion
    U hv.1 (t.leaf_proper hp U hU) hv.2

open GlobalPairEmbedding GlobalSafeRemainder

/-- Completion of the same original finite stopping-cell open component. -/
theorem actual_component_boundaryCompletion
    (q : ℕ) (A : Finset GCell) (hA : ∀ c ∈ A, GlobalStops q c)
    (x : stablePlane) (hx : x ∈ interior (carrier A)) :
    HasBoundaryCompletion ↥(pathComponentIn (interior (carrier A)) x) := by
  let U := pathComponentIn (interior (carrier A)) x
  have hO := actual_component_controlled q A hA x hx
  have hp : (planeToSphere '' U)ᶜ.Nonempty := by
    refine ⟨infinity, ?_⟩
    rintro ⟨y, hy, he⟩
    exact planeToSphere_ne_infinity y he
  obtain ⟨c, hc⟩ := original_controlled_completion (planeToSphere '' U) hO hp
  let e := planeToSphere_isOpenEmbedding.isEmbedding.homeomorphImage U
  exact ⟨c.along e, boundaryCharts_along halfInterior c e hc⟩

/-- A genuine compact manifold completion; its interior map is the constructed
inclusion of the original open component. -/
theorem actual_component_manifoldCompletion
    (q : ℕ) (A : Finset GCell) (hA : ∀ c ∈ A, GlobalStops q c)
    (x : stablePlane) (hx : x ∈ interior (carrier A)) :
    ∃ c : Completion ↥(pathComponentIn (interior (carrier A)) x),
      ∃ charted : ChartedSpace H3 c.Carrier,
        letI := charted
        SecondCountableTopology c.Carrier ∧ IsManifold (𝓡∂ 3) 0 c.Carrier ∧
          (𝓡∂ 3).interior c.Carrier = c.core ∧
          ∃ e : ↥(pathComponentIn (interior (carrier A)) x) ≃ₜ ↥((𝓡∂ 3).interior c.Carrier),
            ∀ y, (e y).val = c.inclusion y := by
  letI : ChartedSpace E3 stablePlane := planeEuclideanHomeomorph.symm.chartedSpace
  letI : ChartedSpace E3 ↥(pathComponentIn (interior (carrier A)) x) :=
    openSubsetAtlas _ (GlobalFiniteComponents.global_open_component_isOpen A x)
  obtain ⟨c, bc⟩ := actual_component_boundaryCompletion q A hA x hx
  refine ⟨c, completedAtlas c bc, ?_⟩
  letI := completedAtlas c bc
  exact ⟨completedAtlas_secondCountable c bc, inferInstance, completed_manifold_interior c bc,
    interiorHomeomorph c bc, fun _ => rfl⟩

end RauzyN4.OriginalControlledCompletionCertified
