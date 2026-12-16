import RauzyN4.FrozenEssentialDiskGoal
import RauzyN4.FiniteCompressionCertified

/-! Actual essential compression from the literal boundary inclusion.

The already paid Loop Theorem is applied to N itself. This differs from an
ambient disk-in-neighborhood producer: it proves that the disk lies on the
original core side and meets the ENTIRE original boundary only at its rim.
Orientation is derived from the rank-three embedding, rather than assumed.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.EssentialDiskBridge

open EssentialDiskGoal InteriorCompressionGoal HandleReconstructionGoal
open AmbientCompressionGoal
set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- A finite three-manifold actually embedded in a rank-three real vector
space inherits an orientation. The enclosing simplex is only used to choose
the orientation; the core itself is not replaced or enlarged. -/
theorem orientable_of_actual_three_dimensional_embedding
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N)
    (hdim : Module.finrank ℝ E = 3) : IsOrientable 3 N := by
  obtain ⟨T, _, hTcard, hNT⟩ := exists_affineIndependent_openSimplex_superset
    3 hdim (isPolyhedron_space N).isCompact.isBounded
  exact isOrientable_of_space_subset_convexHull N hN T hTcard
    (hNT.trans (openSimplex_subset_convexHull T))

/-- A nontrivial kernel class of the actual boundary inclusion yields an
essential proper disk in the same original N. -/
theorem exists_essential_proper_disk_of_nontrivial_kernel
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N)
    (hdim : Module.finrank ℝ E = 3)
    (c : ConnectedComponents (boundaryComplex 3 N).space)
    (x : (connectedComponentComplex (boundaryComplex 3 N) c).space)
    (g : FundamentalGroup (connectedComponentComplex (boundaryComplex 3 N) c).space x)
    (hg : g ≠ 1)
    (hnull : FundamentalGroup.map (boundaryComponentInclusion N c) x g = 1) :
    ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧
      D ⊆ N.space ∧ D ∩ frontier N.space = r '' stdSimplexBoundary 2 ∧
      ∃ hboundary : r '' stdSimplexBoundary 2 ⊆
          (connectedComponentComplex (boundaryComplex 3 N) c).space,
        ¬ (ContinuousMap.inclusion hboundary).Nullhomotopic := by
  letI : Finite (boundaryComplex 3 N).faces :=
    (boundaryComplex_faces_finite 3 N).to_subtype
  have hsub : (connectedComponentComplex (boundaryComplex 3 N) c).space ⊆ N.space := by
    intro y hy
    exact boundaryComplex_space_subset 3 N
      ((iUnion_connectedComponentComplex_space (boundaryComplex 3 N)).subset
        (mem_iUnion.mpr ⟨c, hy⟩))
  obtain ⟨γ, hγ, hγnull⟩ :=
    exists_non_nullhomotopic_freeLoop_of_nontrivial_fundamentalGroup_kernel
      (boundaryComponentInclusion N c) x g hg hnull
  change ((ContinuousMap.inclusion hsub).comp γ).Nullhomotopic at hγnull
  obtain ⟨D, r, hr, hDN, hDbd, hboundary, hnon⟩ :=
    RelativeSurfaceCore.pinned_loop_theorem N inferInstance hN
      (orientable_of_actual_three_dimensional_embedding N hN hdim)
      c hsub γ hγnull hγ
  refine ⟨D, r, hr, hDN, ?_, hboundary, hnon⟩
  rw [frontier_space_eq_boundaryComplex_space_of_finrank hdim N hN]
  exact hDbd

/-- Noninjectivity suffices; neither a specific kernel element nor a disk is
left for the caller to construct. -/
theorem exists_essential_proper_disk_of_noninjective
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N)
    (hdim : Module.finrank ℝ E = 3)
    (c : ConnectedComponents (boundaryComplex 3 N).space)
    (x : (connectedComponentComplex (boundaryComplex 3 N) c).space)
    (hnot : ¬ Function.Injective
      (FundamentalGroup.map (boundaryComponentInclusion N c) x)) :
    ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧
      D ⊆ N.space ∧ D ∩ frontier N.space = r '' stdSimplexBoundary 2 ∧
      ∃ hboundary : r '' stdSimplexBoundary 2 ⊆
          (connectedComponentComplex (boundaryComplex 3 N) c).space,
        ¬ (ContinuousMap.inclusion hboundary).Nullhomotopic := by
  have hkernel : ∃ g : FundamentalGroup
      (connectedComponentComplex (boundaryComplex 3 N) c).space x,
      g ≠ 1 ∧ FundamentalGroup.map (boundaryComponentInclusion N c) x g = 1 := by
    by_contra hn
    apply hnot
    apply (injective_iff_map_eq_one _).mpr
    intro g hg
    by_contra hne
    exact hn ⟨g, hne, hg⟩
  obtain ⟨g, hg, hnull⟩ := hkernel
  exact exists_essential_proper_disk_of_nontrivial_kernel N hN hdim c x g hg hnull

/-- The disk is immediately consumed by the accepted actual interior cut and
handle reconstruction, then by the original ambient-image equations. -/
theorem actual_essential_compression_of_noninjective
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (hNc : IsConnected N.space)
    (hdim : Module.finrank ℝ E = 3)
    (c : ConnectedComponents (boundaryComplex 3 N).space)
    (x : (connectedComponentComplex (boundaryComplex 3 N) c).space)
    (hnot : ¬ Function.Injective
      (FundamentalGroup.map (boundaryComponentInclusion N c) x))
    (U : Set E) (hU : IsOpen U) (hNU : N.space ⊆ U) :
    EssentialCompressionOutput N c U hNU := by
  obtain ⟨D, r, hr, hDN, hDfront, hboundary, hnon⟩ :=
    exists_essential_proper_disk_of_noninjective N hN hdim c x hnot
  obtain ⟨d, hsep, hnsep⟩ :=
    HandleReconstructionCertified.actual_interior_compression_with_reconstruction
      N hN hNc hdim c D U r hr hDN hDfront hboundary hU hNU
  obtain ⟨hasep, hansep⟩ :=
    FiniteCompressionCertified.original_frozen_goal N hNc D U r d hNU
  exact ⟨D, r, hr, hDN, hDfront, hboundary, hnon, d,
    hsep, hnsep, hasep, hansep⟩

/-- The independently frozen original-object target is consumed unchanged. -/
theorem original_frozen_goal : FrozenEssentialDiskGoal (E := E) := by
  intro N instN hN hNc hdim c x hnot U hU hNU
  exact actual_essential_compression_of_noninjective
    N hN hNc hdim c x hnot U hU hNU

/-- A stage has a genuine alternative: all actual boundary inclusions are
injective, or an actual essential compression with every reconstruction and
ambient-image conclusion is produced. This does not identify the injective
terminal branch with a sphere or a ball. -/
theorem boundary_incompressible_or_actual_essential_compression
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (hNc : IsConnected N.space)
    (hdim : Module.finrank ℝ E = 3)
    (U : Set E) (hU : IsOpen U) (hNU : N.space ⊆ U) :
    (∀ (c : ConnectedComponents (boundaryComplex 3 N).space)
      (x : (connectedComponentComplex (boundaryComplex 3 N) c).space),
      Function.Injective (FundamentalGroup.map (boundaryComponentInclusion N c) x)) ∨
    ∃ c : ConnectedComponents (boundaryComplex 3 N).space,
      EssentialCompressionOutput N c U hNU := by
  by_cases hall : ∀ (c : ConnectedComponents (boundaryComplex 3 N).space)
      (x : (connectedComponentComplex (boundaryComplex 3 N) c).space),
      Function.Injective (FundamentalGroup.map (boundaryComponentInclusion N c) x)
  · exact Or.inl hall
  · push_neg at hall
    obtain ⟨c, x, hnot⟩ := hall
    exact Or.inr ⟨c, actual_essential_compression_of_noninjective
      N hN hNc hdim c x hnot U hU hNU⟩

end RauzyN4.EssentialDiskBridge
