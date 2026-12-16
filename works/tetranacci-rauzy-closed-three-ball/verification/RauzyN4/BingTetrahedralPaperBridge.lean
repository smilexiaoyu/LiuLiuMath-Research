import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import RauzyN4.TetranacciProjectedPrefixClosure
import RauzyN4.OriginalBallTwoObligations

/-! The tetrahedral target in the tameness conclusion of Bing's Theorem 4
and the round target of the projected-prefix pair. -/

noncomputable section
open Set Topology Metric
open scoped ContinuousMap

namespace RauzyN4.BingTetrahedralPaperBridge

open R148ActualEuclideanBoundarySphere R148ActualSphereCompactification
open TetranacciFixedWord

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- Rounding a nondegenerate tetrahedron in its actual ambient dimension. -/
theorem tetrahedron_rounding (Δ : Affine.Simplex ℝ Space3 3) :
    ∃ R : Space3 ≃ₜ Space3,
      R '' interior Δ.closedInterior = ball (0 : Space3) 1 ∧
      R '' Δ.closedInterior = closedBall (0 : Space3) 1 ∧
      R '' frontier Δ.closedInterior = sphere (0 : Space3) 1 := by
  have hconv : Convex ℝ Δ.closedInterior := by
    rw [← Δ.convexHull_eq_closedInterior]
    exact convex_convexHull ℝ _
  have hnon : (interior Δ.closedInterior).Nonempty := by
    rw [← Δ.convexHull_eq_closedInterior, interior_convexHull_nonempty_iff_affineSpan_eq_top]
    exact Δ.span_eq_top finrank_euclideanSpace_fin
  obtain ⟨R, hi, hc, hf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    hconv hnon Δ.isCompact_closedInterior.isBounded
  rw [Δ.isClosed_closedInterior.closure_eq] at hc
  exact ⟨R, hi, hc, hf⟩

/-- Conditional translation of the tetrahedral conclusion of Bing's Theorem 4
into the round-sphere formulation for all closed sphere embeddings. -/
theorem bingSphereStraightening_of_tetrahedral_taming
    (hTame : ∀ f : C(StandardSphere, Space3), IsClosedEmbedding f →
      OriginalBallTwoObligations.ComplementSmallCircleFilling (range f) →
      ∃ (Δ : Affine.Simplex ℝ Space3 3) (α : Space3 ≃ₜ Space3),
        α '' range f = frontier Δ.closedInterior) :
    OriginalBallTwoObligations.BingSphereStraightening := by
  intro f hf hfill
  obtain ⟨Δ, α, hα⟩ := hTame f hf hfill
  obtain ⟨R, _, _, hR⟩ := tetrahedron_rounding Δ
  refine ⟨α.trans R, ?_⟩
  calc
    (α.trans R) '' range f = R '' (α '' range f) := (Set.image_image R α _).symm
    _ = sphere (0 : Space3) 1 := by rw [hα, hR]

/-- For the actual compact regular closed tile, inclusion of the carried
boundary in the tetrahedral frontier already identifies both exact images. -/
theorem actual_tile_of_tetrahedral_boundary_inclusion
    (Δ : Affine.Simplex ℝ Space3 3) (α : Space3 ≃ₜ Space3)
    (hfaces : α '' range boundaryEmbedding ⊆ frontier Δ.closedInterior) :
    α '' euclideanTile = Δ.closedInterior ∧
      α '' range boundaryEmbedding = frontier Δ.closedInterior := by
  obtain ⟨R, _, hbody, hfront⟩ := tetrahedron_rounding Δ
  have hboundary : (α.trans R) '' frontier euclideanTile ⊆ sphere (0 : Space3) 1 := by
    calc
      (α.trans R) '' frontier euclideanTile = R '' (α '' range boundaryEmbedding) := by
        rw [boundaryEmbedding_range_eq_frontier]
        exact (Set.image_image R α _).symm
      _ ⊆ R '' frontier Δ.closedInterior := image_mono hfaces
      _ = sphere (0 : Space3) 1 := hfront
  have hnon : euclideanTile.Nonempty := by
    rw [← closureInside]
    exact euclideanInside_isConnected.nonempty.mono subset_closure
  have hround := AmbientSphereSide.same_homeomorph_image_body euclideanTile
    euclideanTile_isCompact hnon euclideanTile_regularClosed (α.trans R) 1 zero_lt_one hboundary
  have heq : R '' (α '' euclideanTile) = R '' Δ.closedInterior :=
    (Set.image_image R α _).trans (hround.trans hbody.symm)
  have htile : α '' euclideanTile = Δ.closedInterior := by
    simpa only [R.preimage_image] using congrArg (fun S : Set Space3 => R ⁻¹' S) heq
  exact ⟨htile, by rw [boundaryEmbedding_range_eq_frontier, α.image_frontier, htile]⟩

/-- The rounding `R` and the composite ambient map `Φ` are exhibited. The
same `Φ` carries the literal projected-prefix closure and all three regions. -/
theorem projected_prefix_pair_of_tetrahedral_boundary_inclusion
    (Δ : Affine.Simplex ℝ Space3 3) (α : Space3 ≃ₜ Space3)
    (hfaces : α '' range boundaryEmbedding ⊆ frontier Δ.closedInterior) :
    ∃ (R : Space3 ≃ₜ Space3) (Φ : stablePlane ≃ₜ Space3),
      Φ = planeEuclideanHomeomorph.trans (α.trans R) ∧
      R '' frontier Δ.closedInterior = sphere (0 : Space3) 1 ∧
      Φ '' closure (range projectedPrefix) = closedBall (0 : Space3) 1 ∧
      Φ '' frontier (closure (range projectedPrefix)) = sphere (0 : Space3) 1 ∧
      Φ '' interior (closure (range projectedPrefix)) = ball (0 : Space3) 1 ∧
      Φ '' (closure (range projectedPrefix))ᶜ = (closedBall (0 : Space3) 1)ᶜ := by
  obtain ⟨_, htet⟩ := actual_tile_of_tetrahedral_boundary_inclusion Δ α hfaces
  obtain ⟨R, _, _, hR⟩ := tetrahedron_rounding Δ
  let H := α.trans R
  let Φ := planeEuclideanHomeomorph.trans H
  have hH : H '' range boundaryEmbedding = sphere (0 : Space3) 1 := by
    calc
      H '' range boundaryEmbedding = R '' (α '' range boundaryEmbedding) :=
        (Set.image_image R α _).symm
      _ = sphere (0 : Space3) 1 := by rw [htet, hR]
  have hΦ : Φ '' frontier (planeTranslate 0) = sphere (0 : Space3) 1 := by
    rw [boundaryEmbedding_range] at hH
    exact (Set.image_image H planeEuclideanHomeomorph (frontier (planeTranslate 0))).symm.trans hH
  rw [closure_projectedPrefixes_eq_planeTile]
  exact ⟨R, Φ, rfl, hR, OriginalBallSide.same_map_original_body Φ hΦ, hΦ,
    OriginalBallSide.same_map_original_interior Φ hΦ, OriginalBallSide.same_map_original_exterior Φ hΦ⟩

/-- The paper uses spectral coordinates on the projection plane. The
tetrahedral witness may be given in any specified chart J of that plane.
The final map in the conclusion starts in those very coordinates. -/
theorem projected_prefix_pair_in_coordinates
    (J : stablePlane ≃ₜ Space3) (Δ : Affine.Simplex ℝ Space3 3) (α : Space3 ≃ₜ Space3)
    (hfaces : α '' frontier (J '' closure (range projectedPrefix)) ⊆ frontier Δ.closedInterior) :
    ∃ R : Space3 ≃ₜ Space3,
      let Φ := J.trans (α.trans R)
      R '' frontier Δ.closedInterior = sphere (0 : Space3) 1 ∧
      Φ '' closure (range projectedPrefix) = closedBall (0 : Space3) 1 ∧
      Φ '' frontier (closure (range projectedPrefix)) = sphere (0 : Space3) 1 ∧
      Φ '' interior (closure (range projectedPrefix)) = ball (0 : Space3) 1 ∧
      Φ '' (closure (range projectedPrefix))ᶜ = (closedBall (0 : Space3) 1)ᶜ := by
  let Q := planeEuclideanHomeomorph
  let carried := (Q.symm.trans J).trans α
  have inc : carried '' range boundaryEmbedding ⊆ frontier Δ.closedInterior := by
    rw [boundaryEmbedding_range]
    rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    change α (J (Q.symm (Q z))) ∈ _
    rw [Q.symm_apply_apply]
    apply hfaces
    rw [← J.image_frontier,closure_projectedPrefixes_eq_planeTile]
    exact mem_image_of_mem α (mem_image_of_mem J hz)
  obtain ⟨R,Φ,hΦ,paid⟩ := projected_prefix_pair_of_tetrahedral_boundary_inclusion Δ carried inc
  have same : Φ = J.trans (α.trans R) := by
    rw [hΦ]
    apply Homeomorph.ext
    intro z
    change R (α (J (Q.symm (Q z)))) = R (α (J z))
    rw [Q.symm_apply_apply]
  exact ⟨R,same ▸ paid⟩

end RauzyN4.BingTetrahedralPaperBridge
