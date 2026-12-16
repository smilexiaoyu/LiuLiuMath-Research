import RauzyN4.OriginalFiniteEndResolutionCertified
import RauzyN4.OriginalUnfilledTailClassification

/-! Accepted target of this increment: original finite component ends,
including all unfilled compact obstacles and the actual n4 spherical images.
TerminalCompletion, a compact MANIFOLD with boundary and its root map, is
NOT proved by this finite-component result. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology
namespace RauzyN4.OriginalFiniteEndsCertified
open SphericalCoreDomains R148ActualSphereCompactification
open OriginalComplementComponents OriginalFiniteTails OriginalEndResolution OriginalEndLabels
open OriginalUnfilledTails OriginalFiniteEnds
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local instance : LocallyPathConnectedSpace SphereThree :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree

/-- The previous actual closed-surface group achievement remains consumed
unchanged. This increment does not reopen it or assume TerminalCompletion. -/
theorem inherited_surface_group_principle :
    OriginalM1TwoObligationsGoal.ClosedSurfaceGroupPrinciple :=
  ActualClosedSurfaceGroups.original_closed_surface_group_goal

/-- A finite label set and ALL cofinal compact tail data are produced on the
original domain. Neither a list of ends nor a stable boundary is supplied. -/
theorem actual_finite_end_resolution (O : Set SphereThree) (hO : ControlledDomain O) :
    Finite (ConnectedComponents ↥Oᶜ) ∧ Nonempty (Resolution O (ConnectedComponents ↥Oᶜ)) :=
  ⟨actualComplementFinite O hO,⟨endData O hO⟩⟩

/-- Applies to ANY original compact obstacles, in particular to the earlier
finite polyhedral/saturated cores once they contain this one compact separator. -/
theorem actual_unfilled_tail_classification (O : Set SphereThree) (hO : ControlledDomain O) :
    ∃ S : Set SphereThree, IsCompact S ∧ S⊆O ∧
      ∀ K : Set SphereThree,IsCompact K → K⊆O → S⊆K →
        ∀ x : SphereThree,x∈O\K →
          (∃!i : ConnectedComponents ↥Oᶜ,pathComponentIn (O\K) x=tail O K i) ∨
          (IsCompact (closure (pathComponentIn (O\K) x)) ∧ closure (pathComponentIn (O\K) x)⊆O) := by
  letI := actualComplementFinite O hO
  refine ⟨separator O hO.open_domain (originalBase O hO),
    separator_compact O hO.open_domain (originalBase O hO),
    separator_inside O hO.open_domain (originalBase O hO),?_⟩
  intro K hK hKO hSK x hx
  exact original_component_alternative O hO.open_domain hO.path_connected.isConnected
    K hK hKO (originalBase O hO) hSK hx

/-- Exact persistent-label criterion, beyond the actual separating compactum. -/
theorem actual_unfilled_label_iff_escape (O : Set SphereThree) (hO : ControlledDomain O) :
    ∃ S : Set SphereThree, IsCompact S ∧ S⊆O ∧
      ∀ K : Set SphereThree,IsCompact K → K⊆O → S⊆K →
        ∀ x : SphereThree,x∈O\K →
          ((∃i : ConnectedComponents ↥Oᶜ,pathComponentIn (O\K) x=tail O K i) ↔
            ¬ closure (pathComponentIn (O\K) x)⊆O) := by
  letI := actualComplementFinite O hO
  refine ⟨separator O hO.open_domain (originalBase O hO),
    separator_compact O hO.open_domain (originalBase O hO),
    separator_inside O hO.open_domain (originalBase O hO),?_⟩
  intro K hK hKO hSK x hx
  exact original_component_label_iff_noncompact_closure O hO.open_domain hO.path_connected.isConnected
    K hK hKO (originalBase O hO) hSK hx

/-- Actual inverse-limit threads over a produced cofinal compact sequence. -/
theorem actual_finite_end_threads (O : Set SphereThree) (hO : ControlledDomain O) :
    Finite (OriginalEndThread O hO) ∧
      Nonempty (OriginalEndThread O hO ≃ ConnectedComponents ↥Oᶜ) :=
  ⟨original_thread_labels_finite O hO,⟨originalEndThreadEquiv O hO⟩⟩

theorem actual_end_threads_nonempty (O : Set SphereThree) (hO : ControlledDomain O) (hp : Oᶜ.Nonempty) :
    Nonempty (OriginalEndThread O hO) := by
  obtain ⟨a,ha⟩ := hp
  exact ⟨(originalEndThreadEquiv O hO).symm (ConnectedComponents.mk (⟨a,ha⟩:↥Oᶜ))⟩

/-- The exact old compactification obligation remains explicit. Finite
end labels alone are NOT used as a surrogate for its missing geometry. -/
theorem inherited_M1_from_actual_completion (h : CapTreeCompletion.TerminalCompletion) :
    EndImageFillingGoal.OriginalTwoSidedM1 :=
  ActualClosedSurfaceGroups.original_M1_of_terminal_completion h

end RauzyN4.OriginalFiniteEndsCertified
