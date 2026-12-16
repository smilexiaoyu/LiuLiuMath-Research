import Mathlib.Topology.Connected.Basic

/-! A topological bridge from a boundary trace to the intersection with the
whole closed core.  This file does not construct a thickening or a PL surgery.
It has only a mathlib import, so the argument can be checked independently of
the pinned Loop Theorem bundle.
-/

open Set

namespace RauzyN4.ExteriorCompressionGeometry

set_option autoImplicit false
set_option Elab.async false

/-- A regular closed thickening with preconnected interior, an exterior point,
and a boundary-only trace meets the entire closed core exactly in that trace.
-/
theorem inter_eq_trace_of_regularClosed_of_isPreconnected
    {X : Type*} [TopologicalSpace X] {N B A : Set X}
    (hN : IsClosed N)
    (hBreg : closure (interior B) = B)
    (hBconn : IsPreconnected (interior B))
    (hout : (interior B \ N).Nonempty)
    (htrace : B ∩ frontier N = A)
    (hA : A ⊆ frontier B) :
    B ∩ N = A := by
  classical
  have hcover : interior B ⊆ Nᶜ ∪ interior N := by
    intro x hxB
    by_cases hxN : x ∈ N
    · right
      by_contra hxI
      have hxF : x ∈ frontier N := by
        rw [hN.frontier_eq]
        exact ⟨hxN, hxI⟩
      have hxA : x ∈ A := htrace.subset ⟨interior_subset hxB, hxF⟩
      exact (hA hxA).2 hxB
    · exact Or.inl hxN
  have hdis : Disjoint Nᶜ (interior N) := by
    apply disjoint_left.mpr
    intro x hxN hxI
    exact hxN (interior_subset hxI)
  have hinside : interior B ⊆ Nᶜ :=
    hBconn.subset_left_of_subset_union hN.isOpen_compl isOpen_interior
      hdis hcover hout
  have hclosure : closure (interior B) ⊆ (interior N)ᶜ :=
    closure_minimal
      (fun x hxB hxI => hinside hxB (interior_subset hxI))
      isOpen_interior.isClosed_compl
  have havoid : B ⊆ (interior N)ᶜ := by
    rwa [hBreg] at hclosure
  apply Subset.antisymm
  · rintro x ⟨hxB, hxN⟩
    apply htrace.subset
    refine ⟨hxB, ?_⟩
    rw [hN.frontier_eq]
    exact ⟨hxN, havoid hxB⟩
  · intro x hxA
    have hx := htrace.symm.subset hxA
    exact ⟨hx.1, hN.frontier_subset hx.2⟩

end RauzyN4.ExteriorCompressionGeometry

#print axioms
  RauzyN4.ExteriorCompressionGeometry.inter_eq_trace_of_regularClosed_of_isPreconnected

open Lean Elab Command in
run_cmd do
  let target := `RauzyN4.ExteriorCompressionGeometry.inter_eq_trace_of_regularClosed_of_isPreconnected
  let env ← getEnv
  let some ci := env.find? target | throwError "MISSING_EXTERIOR_INTERSECTION_TARGET"
  unless ci.isTheorem do throwError "EXTERIOR_INTERSECTION_TARGET_NOT_THEOREM"
  if ci.isUnsafe || ci.isPartial then throwError "UNSAFE_EXTERIOR_INTERSECTION_TARGET"
  let axs ← Lean.collectAxioms target
  for ax in axs do
    unless ax == `propext || ax == `Classical.choice || ax == `Quot.sound do
      throwError "UNPAID_EXTERIOR_INTERSECTION_AXIOM {ax}"
  logInfo m!"EXTERIOR_INTERSECTION_TARGET_ACCEPTED {axs.toList}"
