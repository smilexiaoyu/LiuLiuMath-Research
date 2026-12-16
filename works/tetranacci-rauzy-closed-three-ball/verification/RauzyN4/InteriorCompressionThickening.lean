import RauzyN4.ExteriorCompressionThickening

/-!
# Actual thickening of a proper interior compression disk

The fixed spanning-disk prism theorem works on either side of its surface.
We first isolate the specified boundary component, as in the accepted exterior
construction.  The interior of the resulting ball avoids the entire original
boundary.  A point of the proper disk away from its boundary forces that
connected interior to lie on the interior side of the original core.

This is a new interior-side proof.  The exterior thickening theorem itself is
not applied with its incompatible disk/core intersection hypothesis.
No cut-complement manifold or one-handle restoration is assumed here.
-/

noncomputable section

open Set Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.InteriorCompressionGeometry

set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

open Classical in
/-- A genuine proper disk in the original core has a centered PL three-ball
thickening on the interior side, with its trace on the whole original boundary
equal to the actual prism annulus.  Essentiality is not required for this local
geometric construction. -/
theorem exists_interior_disk_thickening_at_boundary_component
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N)
    (hdim : Module.finrank ℝ E = 3)
    (c : ConnectedComponents (boundaryComplex 3 N).space)
    {D U : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D)
    (hDN : D ⊆ N.space)
    (hDfront : D ∩ frontier N.space = r '' stdSimplexBoundary 2)
    (hboundary : r '' stdSimplexBoundary 2 ⊆
      (connectedComponentComplex (boundaryComplex 3 N) c).space)
    (hU : IsOpen U) (hDU : D ⊆ U) :
    ∃ (B W : Set E) (f : (Fin 3 → ℝ) × ℝ → E) (ρ : E × ℝ → E),
      IsPLBall 3 B ∧ B ⊆ U ∧ B ⊆ N.space ∧ D ⊆ B ∧
      interior B ⊆ interior N.space ∧
      D \ frontier N.space ⊆ interior B ∧
      D ∩ frontier B = r '' stdSimplexBoundary 2 ∧
      B ∩ frontier N.space = W ∧
      W ⊆ frontier N.space ∧ W ⊆ frontier B ∧ IsPolyhedron W ∧
      IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) B ∧
      (∀ x ∈ stdSimplex ℝ (Fin 3), f (x, 0) = r x) ∧
      W = f '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1) ∧
      IsPLHomeomorphOn ρ
        ((r '' stdSimplexBoundary 2) ×ˢ Icc (-1 : ℝ) 1) W ∧
      (∀ x ∈ r '' stdSimplexBoundary 2, ρ (x, 0) = x) := by
  classical
  let F := boundaryComplex 3 N
  let S := connectedComponentComplex F c
  letI : Finite F.faces := (boundaryComplex_faces_finite 3 N).to_subtype
  letI : Finite S.faces := (connectedComponentComplex_faces_finite F c).to_subtype
  have hF : IsCombinatorialManifold 2 F :=
    isCombinatorialManifold_boundaryComplex N hN
  have hS : IsCombinatorialManifold 2 S := hF.connectedComponentComplex c
  have hSc : IsConnected S.space := isConnected_connectedComponentComplex_space F c
  have hfront : frontier N.space = F.space :=
    frontier_space_eq_boundaryComplex_space_of_finrank hdim N hN
  have hSF : S.space ⊆ frontier N.space := by
    rw [hfront]
    intro x hx
    exact (iUnion_connectedComponentComplex_space F).subset (mem_iUnion.mpr ⟨c, hx⟩)
  have hNc : IsClosed N.space := (isPolyhedron_space N).isClosed
  have hrest : IsClosed (frontier N.space \ S.space) := by
    rw [hfront]
    exact ExteriorCompressionGeometry.isClosed_sdiff_connectedComponentComplex F c
  let V : Set E := U \ (frontier N.space \ S.space)
  have hV : IsOpen V := hU.sdiff hrest
  have hDV : D ⊆ V := by
    intro x hxD
    refine ⟨hDU hxD, ?_⟩
    rintro ⟨hxF, hxS⟩
    exact hxS (hboundary (hDfront.subset ⟨hxD, hxF⟩))
  have hDS : D ∩ S.space = r '' stdSimplexBoundary 2 := by
    apply Subset.antisymm
    · rintro x ⟨hxD, hxS⟩
      exact hDfront.subset ⟨hxD, hSF hxS⟩
    · intro x hx
      exact ⟨(hDfront.symm.subset hx).1, hboundary hx⟩
  obtain ⟨B, W, D₀, D₁, f, ρ, r₀, r₁,
      hB, hBV, hDB, hinside, hDbdB, _, hf, hcenter, hwall,
      hW, hWpoly, _, hρ, hzero, _, _, _, _, hBfront, _, _, _, _⟩ :=
    hS.exists_compression_neighborhood_of_spanning_disk S hSc hdim hr hDS hV hDV
  have htrace : B ∩ frontier N.space = W := by
    apply Subset.antisymm
    · rintro x ⟨hxB, hxF⟩
      have hxS : x ∈ S.space := by
        by_contra hxS
        exact (hBV hxB).2 ⟨hxF, hxS⟩
      exact hwall.subset ⟨hxS, hxB⟩
    · intro x hxW
      have hx := hwall.symm.subset hxW
      exact ⟨hx.2, hSF hx.1⟩
  have hWfront : W ⊆ frontier B := by
    intro x hx
    rw [hBfront]
    exact Or.inl (Or.inl hx)
  have hdis : Disjoint (interior B) (frontier N.space) := by
    apply disjoint_left.mpr
    intro x hxB hxN
    exact (hWfront (htrace.subset ⟨interior_subset hxB, hxN⟩)).2 hxB
  have hinsideN : interior B ⊆ interior N.space := by
    obtain ⟨x, hxD, hxJ⟩ := hr.isConnected_sdiff_image_stdSimplexBoundary.nonempty
    have hxF : x ∉ frontier N.space := fun hx => hxJ (hDfront.subset ⟨hxD, hx⟩)
    have hxS : x ∉ S.space := fun hx => hxF (hSF hx)
    have hxB : x ∈ interior B := hinside ⟨hxD, hxS⟩
    have hxN : x ∈ interior N.space :=
      (mem_interior_iff_notMem_frontier (hDN hxD)).mpr hxF
    exact IsPreconnected.subset_interior_of_disjoint_frontier
      (hB.isConnected_interior_of_finrank hdim).isPreconnected hdis ⟨x, hxB, hxN⟩
  have hBN : B ⊆ N.space := by
    rw [← hB.closure_interior_of_finrank hdim]
    exact closure_minimal (hinsideN.trans interior_subset) hNc
  refine ⟨B, W, f, ρ, hB, (fun x hx => (hBV hx).1), hBN, hDB, hinsideN, ?_,
    hDbdB, htrace, (fun x hx => (htrace.symm.subset hx).2), hWfront,
    hWpoly, hf, hcenter, hW, hρ, hzero⟩
  rintro x ⟨hxD, hxF⟩
  exact hinside ⟨hxD, fun hxS => hxF (hSF hxS)⟩

end RauzyN4.InteriorCompressionGeometry
