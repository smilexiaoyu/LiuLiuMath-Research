import RauzyN4.PinnedLoopCompatible
import RauzyN4.ExteriorCompressionIntersection

/-! Actual exterior disk thickenings with an exact intersection with the whole
finite PL core.  The compatible kernel replay supplies SpanningDiskCompression, while its
ordinary import boundary supplies BallRegularClosed and ComponentComplex.

No original module from the pinned bundle is imported alongside it.  The short
component-complement argument below avoids importing ComponentComplement,
which is outside the selected compiled closure.

This file does not assert that the union is a PL manifold, identify its boundary,
or compute its fundamental group.  Those are separate surgery obligations.
-/

noncomputable section

open Set Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ExteriorCompressionGeometry

set_option autoImplicit false
set_option Elab.async false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- The other components of a finite polyhedron form a closed subset of the
ambient space.  This pays the closed obstacle used to shrink the disk's open
neighborhood before applying the compression-neighborhood construction. -/
theorem isClosed_sdiff_connectedComponentComplex
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (c : ConnectedComponents K.space) :
    IsClosed (K.space \ (connectedComponentComplex K c).space) := by
  classical
  letI : Finite (ConnectedComponents K.space) := finite_connectedComponents_space K
  letI (d : ConnectedComponents K.space) :
      Finite (connectedComponentComplex K d).faces :=
    (connectedComponentComplex_faces_finite K d).to_subtype
  have hparts : K.space \ (connectedComponentComplex K c).space =
      ⋃ d : {d : ConnectedComponents K.space // d ≠ c},
        (connectedComponentComplex K d).space := by
    ext x
    constructor
    · rintro ⟨hxK, hxc⟩
      obtain ⟨d, hxd⟩ := mem_iUnion.mp
        ((iUnion_connectedComponentComplex_space K).symm.subset hxK)
      have hdc : d ≠ c := fun heq => hxc (heq ▸ hxd)
      exact mem_iUnion.mpr ⟨⟨d, hdc⟩, hxd⟩
    · intro hx
      obtain ⟨d, hxd⟩ := mem_iUnion.mp hx
      exact ⟨(iUnion_connectedComponentComplex_space K).subset
          (mem_iUnion.mpr ⟨d, hxd⟩),
        disjoint_left.mp (pairwise_disjoint_connectedComponentComplex_space K
          d.property) hxd⟩
  rw [hparts]
  exact (IsPolyhedron.iUnion
    fun (d : {d : ConnectedComponents K.space // d ≠ c}) =>
      isPolyhedron_space (connectedComponentComplex K d.val)).isClosed

open Classical in
/-- An actual exterior PL disk attached to a selected boundary component has
a PL three-ball thickening inside the requested open set.  Its intersection
with the WHOLE original core is exactly the actual product annulus.

The input `hDN` is only the original disk/core trace.  No intersection statement
about the as-yet-unconstructed thickening is assumed.  Essentiality of the
attaching loop is not needed for this local construction.
-/
theorem exists_exterior_disk_thickening_at_boundary_component
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N)
    (hdim : Module.finrank ℝ E = 3)
    (c : ConnectedComponents (boundaryComplex 3 N).space)
    {D U : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D)
    (hDN : D ∩ N.space = r '' stdSimplexBoundary 2)
    (hboundary : r '' stdSimplexBoundary 2 ⊆
      (connectedComponentComplex (boundaryComplex 3 N) c).space)
    (hU : IsOpen U) (hDU : D ⊆ U) :
    ∃ (B W : Set E) (f : (Fin 3 → ℝ) × ℝ → E) (ρ : E × ℝ → E),
      IsPLBall 3 B ∧ B ⊆ U ∧ D ⊆ B ∧
      D \ N.space ⊆ interior B ∧
      D ∩ frontier B = r '' stdSimplexBoundary 2 ∧
      B ∩ N.space = W ∧ W ⊆ frontier N.space ∧ W ⊆ frontier B ∧
      IsPolyhedron W ∧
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
  have hSN : S.space ⊆ N.space := hSF.trans hNc.frontier_subset
  have hrest : IsClosed (frontier N.space \ S.space) := by
    rw [hfront]
    exact isClosed_sdiff_connectedComponentComplex F c
  let V : Set E := U \ (frontier N.space \ S.space)
  have hV : IsOpen V := hU.sdiff hrest
  have hDV : D ⊆ V := by
    intro x hxD
    refine ⟨hDU hxD, ?_⟩
    rintro ⟨hxF, hxS⟩
    exact hxS (hboundary (hDN.subset ⟨hxD, hNc.frontier_subset hxF⟩))
  have hDS : D ∩ S.space = r '' stdSimplexBoundary 2 := by
    apply Subset.antisymm
    · rintro x ⟨hxD, hxS⟩
      exact hDN.subset ⟨hxD, hSN hxS⟩
    · intro x hx
      exact ⟨(hDN.symm.subset hx).1, hboundary hx⟩
  obtain ⟨B, W, D₀, D₁, f, ρ, r₀, r₁,
      hB, hBV, hDB, hinside, hDfront, _, hf, hcenter, hwall,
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
  have hout : (interior B \ N.space).Nonempty := by
    obtain ⟨x, hxD, hxJ⟩ := hr.isConnected_sdiff_image_stdSimplexBoundary.nonempty
    have hxN : x ∉ N.space := fun hx => hxJ (hDN.subset ⟨hxD, hx⟩)
    have hxS : x ∉ S.space := fun hx => hxN (hSN hx)
    exact ⟨x, hinside ⟨hxD, hxS⟩, hxN⟩
  have hmeet : B ∩ N.space = W :=
    inter_eq_trace_of_regularClosed_of_isPreconnected hNc
      (hB.closure_interior_of_finrank hdim)
      (hB.isConnected_interior_of_finrank hdim).isPreconnected
      hout htrace hWfront
  refine ⟨B, W, f, ρ, hB, (fun x hx => (hBV hx).1), hDB, ?_,
    hDfront, hmeet, (fun x hx => (htrace.symm.subset hx).2), hWfront,
    hWpoly, hf, hcenter, hW, hρ, hzero⟩
  rintro x ⟨hxD, hxN⟩
  exact hinside ⟨hxD, fun hxS => hxN (hSN hxS)⟩

end RauzyN4.ExteriorCompressionGeometry

#print axioms RauzyN4.ExteriorCompressionGeometry.isClosed_sdiff_connectedComponentComplex
#print axioms
  RauzyN4.ExteriorCompressionGeometry.exists_exterior_disk_thickening_at_boundary_component

set_option maxHeartbeats 0
open Lean Elab Command in
run_cmd do
  let targets : List Name := [
    `RauzyN4.ExteriorCompressionGeometry.isClosed_sdiff_connectedComponentComplex,
    `RauzyN4.ExteriorCompressionGeometry.exists_exterior_disk_thickening_at_boundary_component]
  let env ← getEnv
  if env.allImportedModuleNames.contains `RauzyN4.PinnedLoopCertified then
    throwError "ORIGINAL_PINNED_MODULE_MUST_NOT_BE_IMPORTED"
  for target in targets do
    let some ci := env.find? target | throwError "MISSING_EXTERIOR_THICKENING_TARGET {target}"
    unless ci.isTheorem do throwError "EXTERIOR_THICKENING_TARGET_NOT_THEOREM {target}"
    if ci.isUnsafe || ci.isPartial then throwError "UNSAFE_EXTERIOR_THICKENING_TARGET {target}"
    let axs ← Lean.collectAxioms target
    for ax in axs do
      unless ax == `propext || ax == `Classical.choice || ax == `Quot.sound do
        throwError "UNPAID_EXTERIOR_THICKENING_AXIOM {target}: {ax}"
    logInfo m!"EXTERIOR_THICKENING_TARGET_ACCEPTED {target} :: {axs.toList}"
  logInfo "EXTERIOR_THICKENING_TARGET_TOTAL 2"
