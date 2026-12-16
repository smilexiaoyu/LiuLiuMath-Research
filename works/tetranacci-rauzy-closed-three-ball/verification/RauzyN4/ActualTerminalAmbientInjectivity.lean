import RauzyN4.ActualTerminalBoundaryCollar
import RauzyN4.TerminalClosedCoverGluing
import RauzyN4.InteriorHandlePi1

/-! The actual mixed terminal embeds on fundamental groups in the original U.

The closed cover is the complete core and the complete relative closed
exterior.  The whole-boundary hypotheses are derived from BiIncompressible;
the complete boundary collar and all open-cover data are constructed here.
The final map is the literal inclusion of the original carrier into U.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Topology.VanKampen
open RauzyN4.TerminalCollarPrimitives

namespace RauzyN4.ActualTerminalAmbientInjectivity

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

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

/-- Every basepoint in every actual core component is retained.  The only
hypotheses are the original dimension, openness, and BiIncompressible data. -/
theorem biIncompressible_injective {U : Set E}
    (hdim : Module.finrank ℝ E = 3) (hU : IsOpen U)
    (C : MixedCoreGoal.MultiCoreIn U) (h : MixedCoreGoal.BiIncompressible hdim C)
    (b : C.carrier) :
    Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion C.inside) b) := by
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
  have hglue := TerminalCollaredCover.injective_of_collared_closed_cover
    c hPQ hPQmeet hPcl hQcl hleft hright
  let i : C(C.carrier, P) :=
    ⟨fun x => ⟨⟨x.val, C.inside x.property⟩, x.property⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  have hi : Function.Injective (FundamentalGroup.map i b) :=
    injective_fundamentalGroup_map_of_leftInverse i rP (fun _ => rfl) b
  have hPinj := hglue.1 (i b)
  intro p q hpq
  apply hi
  apply hPinj
  change (Path.Homotopic.Quotient.map p i).map (subsetToAmbient P) =
    (Path.Homotopic.Quotient.map q i).map (subsetToAmbient P)
  rw [← Path.Homotopic.Quotient.map_comp, ← Path.Homotopic.Quotient.map_comp]
  exact hpq

/-- The literal map of every actual terminal component is injective at each
of its original points.  Finiteness supplies the component retraction. -/
theorem component_injective {U : Set E}
    (hdim : Module.finrank ℝ E = 3) (hU : IsOpen U)
    (C : MixedCoreGoal.MultiCoreIn U) (h : MixedCoreGoal.BiIncompressible hdim C)
    (a : ConnectedComponents C.carrier)
    (x : (connectedComponentComplex C.complex a).space) :
    Function.Injective (FundamentalGroup.map
      (ContinuousMap.inclusion
        ((ActualCoreComponents.component_subset C.complex a).trans C.inside)) x) := by
  let hsub := ActualCoreComponents.component_subset C.complex a
  let j : C((connectedComponentComplex C.complex a).space, C.carrier) :=
    ContinuousMap.inclusion hsub
  obtain ⟨r, hr⟩ := InteriorHandlePi1.exists_retraction_of_clopen_subcarrier
    hsub (InteriorHandlePi1.isClopen_component_in_carrier C.complex a) x
  have hj : Function.Injective (FundamentalGroup.map j x) :=
    injective_fundamentalGroup_map_of_leftInverse j r hr x
  have hi := biIncompressible_injective hdim hU C h (j x)
  intro p q hpq
  apply hj
  apply hi
  change (Path.Homotopic.Quotient.map p j).map (ContinuousMap.inclusion C.inside) =
    (Path.Homotopic.Quotient.map q j).map (ContinuousMap.inclusion C.inside)
  rw [← Path.Homotopic.Quotient.map_comp, ← Path.Homotopic.Quotient.map_comp]
  exact hpq

end RauzyN4.ActualTerminalAmbientInjectivity
