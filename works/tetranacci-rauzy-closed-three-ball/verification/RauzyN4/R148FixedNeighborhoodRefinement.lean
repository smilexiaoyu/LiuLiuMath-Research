import RauzyN4.R148FixedProtectedBuffers
import RauzyN4.R148FiniteSeamBufferedCircles
import RauzyN4.R148FiniteCircleSegmentation
import RauzyN4.R148SparseSeamCircleCapture

/-!
A fixed open neighborhood can be captured by whole closed stars from EVERY
current finite Jordan refinement.  The open neighborhood and the actual
protected buffer are selected before the universally quantified tree.
The buffered circle and its compatible finite insertion are constructed
after the current tree is supplied.  No geometric certificate is an input
to the public theorem.

This is staging source; native elaboration is performed by the root agent.
-/
noncomputable section
open Set Topology Filter
open DifferentialGeometry.Topology
namespace RauzyN4.R148FixedNeighborhoodRefinement
open R148FiniteJordanProtection R148CellBridges R148JordanRefinementTree
open R148OriginalInteriorLeafStars R148FixedProtectedBuffers
open R148FiniteSeamBufferedCircles R148FiniteCircleSegmentation
open R148SparseSeamCircleCapture
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000

/-- Choose one actual open neighborhood BEFORE any current tree, then
refine each supplied actual tree to capture every star indexed by that
same whole neighborhood.  All old seams and whole-leaf containment survive. -/
theorem fixed_neighborhood_for_all_refinements {P : Cell}
    (p : BoundarySpace) (hpP : p ∈ P.closed)
    (O : Set BoundarySpace) (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ N : Set BoundarySpace, IsOpen N ∧ p ∈ N ∧ N ⊆ O ∧
      ∀ T : Refinement P, ∃ U : Refinement P, Refinement.Extends T U ∧
        ∀ z ∈ N, closedStar U z ⊆ O := by
  classical
  obtain ⟨q,hqP⟩ := P.outside_pathConnected.nonempty
  have hqNot : q ∉ P.closed := by
    have hn : q ∈ P.closedᶜ := (closed_compl P).symm ▸ hqP
    exact hn
  have hpq : p ≠ q := by
    intro he
    exact hqNot (he ▸ hpP)
  let target : Set BoundarySpace := O \ {q}
  have htarget : IsOpen target := hO.sdiff isClosed_singleton
  have hpTarget : p ∈ target := ⟨hpO,hpq⟩
  obtain ⟨B⟩ := exists_fixed_protected_buffer p target (htarget.mem_nhds hpTarget)
  have hqRegion : q ∉ B.region := by
    intro hq
    exact (B.region_subset hq).2 (mem_singleton q)
  let N : Set BoundarySpace := B.inner.inside
  refine ⟨N,B.inner.inside_open,B.center_inner,?_,?_⟩
  · intro z hz
    exact (B.region_subset (B.buffer_subset
      (B.inner_closed_buffer (subset_closure hz)))).1
  · intro T
    obtain ⟨J,hpJ,hJregion,hDJ,hfinite⟩ :=
      exists_finite_seam_buffered_circle T B
    have hJO : J.closed ⊆ O := by
      intro z hz
      exact (B.region_subset (hJregion hz)).1
    have hqJ : q ∈ J.outside := by
      rw [← closed_compl J]
      intro hq
      exact hqRegion (hJregion hq)
    by_cases hsparse : (range J.circle ∩ T.seams).Subsingleton
    · exact sparse_circle_open_kernel_capture T J B.inner p q O hsparse
        hpP B.center_inner hqP hqJ hDJ hJO
    · have htwo : ∃ a ∈ range J.circle ∩ T.seams,
          ∃ b ∈ range J.circle ∩ T.seams, a ≠ b :=
        Set.not_subsingleton_iff.mp hsparse
      exact insert_finite_intersection_circle_and_capture T J hfinite htwo
        N O (subset_closure.trans hDJ) hJO

end RauzyN4.R148FixedNeighborhoodRefinement
