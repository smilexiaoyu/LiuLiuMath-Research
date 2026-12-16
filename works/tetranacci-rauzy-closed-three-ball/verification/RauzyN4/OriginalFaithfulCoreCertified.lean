import RauzyN4.OriginalFaithfulCompactCore

/-!
All original filling and normal-generation hypotheses are paid inside
these consumers.  The final independent target is stated only in the
original controlled domain, its omitted point and the original terminal
alternative.  Actual cap leaves share one finite threshold.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalFaithfulCoreCertified

open SphericalCoreDomains FiniteCapDecomposition OriginalPLSurfaceCore
open OriginalSurfaceCoreExhaustion OriginalComplementComponents
open OriginalIncompressibleEndSurfaces GeometricEngulfingGoal OriginalFaithfulCoreGoal

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

/-- Retain the complete actual result for cross-stage recursion.  The
same original hypotheses pay the tail filling and initial normal data. -/
theorem all_original_results
    (O : Set SphereThree) (hO : ControlledDomain O) (p : SphereThree) (hp : p ∉ O)
    (hSF : ChartwiseSphereFilling O) (hno : ¬ BallEngulfing O p) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ i : Index O,
      ∀ b : surface (sequence O hO p hp n) i,
        Nonempty (OriginalRootNormalMinimalCore.Result O hO p hp n i b) := by
  obtain ⟨M, _, hconf⟩ :=
    OriginalGeometricConfinement.eventual_geometric_anchor O hO p hp hno
  obtain ⟨N, _, hN⟩ := OriginalRootNormalMinimalCore.all_original_after O hO p hp 0
  refine ⟨max M N, ?_⟩
  intro n hn i b
  have hMn : M ≤ n := (le_max_left _ _).trans hn
  have hNn : N ≤ n := (le_max_right _ _).trans hn
  have hfill := OriginalTerminalTailFilling.tail_filling_of_confined O hO p hp hSF
    (sequence O hO p hp n) (hconf n hMn)
  exact hN n hNn hfill i b

/-- The faithful core, all same-carrier geometry, and every source
basepoint are produced for each sufficiently late original end. -/
theorem original_terminal_faithful_core
    (O : Set SphereThree) (hO : ControlledDomain O) (p : SphereThree) (hp : p ∉ O)
    (hSF : ChartwiseSphereFilling O) (hno : ¬ BallEngulfing O p) :
    ∃ N : ℕ, DomainData O hO p hp N := by
  obtain ⟨N, hN⟩ := all_original_results O hO p hp hSF hno
  refine ⟨N, ?_⟩
  intro n hn i b
  obtain ⟨d⟩ := hN n hn i b
  exact ⟨d.referenceStage, d.supportStage, d.state.core,
    d.reference_late, d.support_ge, d.support, d.saturated, d.frozen_coreFacts⟩

theorem original_frozen_goal : FrozenOriginalFaithfulCompactCore :=
  original_terminal_faithful_core

open R148ActualSphereCompactification CapLeafTailConfinement

def LeafData {O : Set SphereThree} (t : CapTree O) (hp : Oᶜ.Nonempty)
    (i : Fin t.leaves.length) (N : ℕ) : Prop :=
  CompletionBoundaryCharts.HasBoundaryCompletion (leafDomain t i) ∨
    DomainData (leafDomain t i) (leafControl t i) (leafPole t hp i)
      (leafPole_outside t hp i) N

theorem each_actual_leaf {O : Set SphereThree} (t : CapTree O) (hp : Oᶜ.Nonempty)
    (i : Fin t.leaves.length) : ∃ N : ℕ, LeafData t hp i N := by
  by_cases h : BallEngulfing (leafDomain t i) (leafPole t hp i)
  · exact ⟨0, Or.inl (OriginalBallUnionCertified.original_frozen_boundary_completion
      (leafDomain t i) (leafControl t i) (leafPole t hp i) (leafPole_outside t hp i)
      (OriginalEngulfingExhaustion.exhaustion _ (leafControl t i) _
        (leafPole_outside t hp i) h))⟩
  · have hSF : ChartwiseSphereFilling (leafDomain t i) :=
      (t.leaf_domains _ (List.get_mem t.leaves i)).2
    obtain ⟨N, hN⟩ := original_terminal_faithful_core
      _ (leafControl t i) _ (leafPole_outside t hp i) hSF h
    exact ⟨N, Or.inr hN⟩

theorem one_stage_all_actual_leaves {O : Set SphereThree}
    (t : CapTree O) (hp : Oᶜ.Nonempty) :
    ∃ N : ℕ, ∀ i : Fin t.leaves.length, LeafData t hp i N := by
  choose threshold hthreshold using each_actual_leaf t hp
  refine ⟨Finset.univ.sup threshold, ?_⟩
  intro i
  rcases hthreshold i with hc | hd
  · exact Or.inl hc
  · exact Or.inr (fun n hn =>
      hd n ((Finset.le_sup (f := threshold) (Finset.mem_univ i)).trans hn))

open GlobalPairEmbedding GlobalSafeRemainder

theorem actual_n4_faithful_compact_cores (q : ℕ) (A : Finset GCell)
    (hA : ∀ c ∈ A, GlobalStops q c) (x : stablePlane)
    (hx : x ∈ interior (carrier A)) :
    let U := planeToSphere '' pathComponentIn (interior (carrier A)) x
    ∃ (t : CapTree U) (hp : Uᶜ.Nonempty) (N : ℕ),
      ∀ i : Fin t.leaves.length, LeafData t hp i N := by
  let U := planeToSphere '' pathComponentIn (interior (carrier A)) x
  obtain ⟨t⟩ := exists_finite_cap_tree U (actual_component_controlled q A hA x hx)
  have hp : Uᶜ.Nonempty := by
    refine ⟨infinity, ?_⟩
    rintro ⟨y, _, he⟩
    exact planeToSphere_ne_infinity y he
  obtain ⟨N, hN⟩ := one_stage_all_actual_leaves t hp
  exact ⟨t, hp, N, hN⟩

end RauzyN4.OriginalFaithfulCoreCertified
