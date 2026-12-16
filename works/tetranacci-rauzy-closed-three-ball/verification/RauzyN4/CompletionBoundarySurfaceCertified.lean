import RauzyN4.ActualCompletionBoundaryApproach

/-! Actual surface production from boundary completion charts. The original
unpaid TerminalCompletion remains visible; no compactification or collar
existence, closed-surface group classification, M1 or ball result is asserted. -/
noncomputable section
open Set Topology
open scoped Manifold
namespace RauzyN4.CompletionBoundarySurfaceCertified
open CompletionGluing CompletionBoundaryCharts CompletionBoundarySurfaceGoal
open CompletionBoundaryDecompositionGoal ActualCompletionBoundarySurface
open ActualCompletionBoundaryAtlas ActualCompletionBoundaryComponents
open CapTreeCompletion GlobalPairEmbedding GlobalSafeRemainder
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem actual_boundary_surface : FrozenActualBoundarySurfaceGoal :=
  ActualCompletionBoundarySurface.original_frozen_goal

theorem actual_complete_surface_decomposition : FrozenBoundaryDecompositionGoal :=
  ActualCompletionBoundaryComponents.original_frozen_goal

theorem actual_uniform_component_capture :
    CompletionBoundaryApproachGoal.FrozenBoundaryApproachGoal :=
  ActualCompletionBoundaryApproach.original_frozen_goal

/-- Original n4 application: the completion is internally obtained from the
same remaining terminal obligation; the surface atlas is no longer supplied. -/
theorem original_component_surface_completion (hTerminal : TerminalCompletion)
    (q : ℕ) (A : Finset GCell) (hA : ∀ d ∈ A, GlobalStops q d)
    (x : stablePlane) (hx : x ∈ interior (carrier A)) :
    ∃ c : Completion ↥(pathComponentIn (interior (carrier A)) x),
      ∃ bc : BoundaryCharts halfInterior c,
        Finite (ComponentIndex c) ∧
        (⋃ i, componentImage c i) = c.coreᶜ ∧
        Pairwise (fun i j => Disjoint (componentImage c i) (componentImage c j)) ∧
        ∀ i, ∃ charts : ChartedSpace Plane2 ↥(componentSet c i), letI := charts
          IsManifold (𝓡 2) 0 ↥(componentSet c i) ∧
          CompactSpace ↥(componentSet c i) ∧
          SecondCountableTopology ↥(componentSet c i) ∧
          PathConnectedSpace ↥(componentSet c i) := by
  obtain ⟨c,bc⟩ := actual_component_boundaryCompletion hTerminal q A hA x hx
  refine ⟨c,bc,boundary_components_finite c bc,componentImages_cover c,
    componentImages_disjoint c,?_⟩
  intro i
  exact ⟨componentAtlas c bc i,component_surface c bc i⟩

theorem inherited_image_to_open_filling : EndImageFillingGoal.UniformOpenSideFillingGoal :=
  OriginalEndImageCertified.original_image_to_exact_filling

theorem inherited_original_M1_exact_criterion :
    ProductEndImageGoal.FrozenLocalFactorizationEquivalenceGoal :=
  OriginalEndImageCertified.original_M1_exact_criterion

theorem inherited_original_boundary_sphere : Goals.RelativeBoundarySphere :=
  OriginalEndImageCertified.inherited_original_boundary_sphere

end RauzyN4.CompletionBoundarySurfaceCertified
