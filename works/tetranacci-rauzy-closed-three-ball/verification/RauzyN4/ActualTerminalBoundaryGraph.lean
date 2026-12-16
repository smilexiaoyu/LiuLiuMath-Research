import RauzyN4.FrozenActualTerminalGraphGoal
import RauzyN4.TerminalBoundaryGraphProduction

/-! Produce the explicit graph cover from the same actual mixed terminal.
The core, relative exterior and entire PL boundary are literal, unchanged
objects.  All overlap group injections and the collar are produced here. -/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Topology.VanKampen
open RauzyN4.TerminalCollarPrimitives

namespace RauzyN4.ActualTerminalBoundaryGraph
open TerminalBoundaryGraphData TerminalBoundaryGraphProduction
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

private theorem injective_map_of_postcompose
    {A B D : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace D]
    (f : C(A, B)) (g : C(B, D)) (h : C(A, D)) (heq : g.comp f = h)
    (a : A) (hh : Function.Injective (FundamentalGroup.map h a)) :
    Function.Injective (FundamentalGroup.map f a) := by
  intro p q hpq
  apply hh
  rw [← heq]
  change Path.Homotopic.Quotient.map p (g.comp f) =
    Path.Homotopic.Quotient.map q (g.comp f)
  rw [Path.Homotopic.Quotient.map_comp, Path.Homotopic.Quotient.map_comp]
  exact congrArg (FundamentalGroup.map g (f a)) hpq

theorem actual_terminal_boundary_graph : ActualTerminalGraphGoal.FrozenActualTerminalGraphGoal := by
  intro E _ _ _ U hdim hU C h
  let A : Set E := C.carrier
  let B : Set E := (interior C.carrier)ᶜ
  let P : Set U := ((↑) : U → E) ⁻¹' A
  let Q : Set U := ((↑) : U → E) ⁻¹' B
  have hAc : IsClosed A := (isPolyhedron_space C.complex).isClosed
  have hregular : closure (interior A) = A :=
    ActualTerminalBoundaryCollar.closure_interior_carrier C.complex C.manifold hdim
  have hAB : A ∪ B = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ A
    · exact Or.inl hx
    · exact Or.inr (fun hi => hx (interior_subset hi))
  have hABmeet : A ∩ B = (boundaryComplex 3 C.complex).space := by
    exact hAc.frontier_eq.symm.trans
      (frontier_space_eq_boundaryComplex_space_of_finrank hdim C.complex C.manifold)
  have hAcl : closure (A \ B) = A := by
    change closure (A \ (interior A)ᶜ) = A
    rw [sdiff_compl, inter_eq_right.mpr interior_subset]
    exact hregular
  have hBcl : closure (B \ A) = B := by
    have hd : B \ A = Aᶜ := by
      ext x
      constructor
      · exact fun hx => hx.2
      · exact fun hx => ⟨fun hi => hx (interior_subset hi), hx⟩
    rw [hd, closure_compl]
  have hPQ : P ∪ Q = univ := by
    change ((↑) : U → E) ⁻¹' A ∪ ((↑) : U → E) ⁻¹' B = univ
    rw [← preimage_union, hAB, preimage_univ]
  have hPQmeet : P ∩ Q = Set.range (ActualTerminalBoundaryCollar.boundaryToAmbient C) := by
    change ((↑) : U → E) ⁻¹' A ∩ ((↑) : U → E) ⁻¹' B = _
    rw [← preimage_inter, hABmeet]
    ext x
    constructor
    · intro hx
      exact ⟨⟨x.val, hx⟩, rfl⟩
    · rintro ⟨s, rfl⟩
      exact s.property
  have hPcl : closure (P \ Q) = P := by
    change closure (((↑) : U → E) ⁻¹' A \ ((↑) : U → E) ⁻¹' B) = _
    rw [← preimage_sdiff,
      ← hU.isOpenEmbedding_subtypeVal.isOpenMap.preimage_closure_eq_closure_preimage
        continuous_subtype_val, hAcl]
  have hQcl : closure (Q \ P) = Q := by
    change closure (((↑) : U → E) ⁻¹' B \ ((↑) : U → E) ⁻¹' A) = _
    rw [← preimage_sdiff,
      ← hU.isOpenEmbedding_subtypeVal.isOpenMap.preimage_closure_eq_closure_preimage
        continuous_subtype_val, hBcl]
  obtain ⟨c⟩ := ActualTerminalBoundaryCollar.exists_boundary_collar hdim hU C
  let rP : C(P, C.carrier) :=
    ⟨fun x => ⟨x.val.val, x.property⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let rQ : C(Q, ↑(U \ interior C.carrier)) :=
    ⟨fun x => ⟨x.val.val, x.val.property, x.property⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  have hleft (s : (boundaryComplex 3 C.complex).space) :
      Function.Injective (FundamentalGroup.map
        ((domainBoundaryInclusion c) (hPQmeet.symm.subset.trans inter_subset_left)) s) := by
    apply injective_map_of_postcompose _ rP (TerminalBoundaryInjectivity.boundaryInclusion C)
    · ext x
      rfl
    · exact TerminalBoundaryInjectivity.whole_boundary_inner_injective C h.1 s
  have hright (s : (boundaryComplex 3 C.complex).space) :
      Function.Injective (FundamentalGroup.map
        ((domainBoundaryInclusion c) (hPQmeet.symm.subset.trans inter_subset_right)) s) := by
    apply injective_map_of_postcompose _ rQ
      (TerminalBoundaryInjectivity.boundaryExteriorInclusion hdim C)
    · ext x
      rfl
    · exact TerminalBoundaryInjectivity.whole_boundary_outer_injective hdim C h.2 s
  change Nonempty (CollaredGraphCover (ActualTerminalBoundaryCollar.boundaryToAmbient C) P Q)
  exact collared_graph_cover c hPQ hPQmeet hPcl hQcl hleft hright

end RauzyN4.ActualTerminalBoundaryGraph
