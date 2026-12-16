import RauzyN4.BingDenseMarkStraightening
import RauzyN4.BingActualFixedWordThreeColor
import RauzyN4.OriginalBallSide

/-! The ambient ball conclusion for the literal projected-prefix closure is
equivalent to frequent hits on any fixed dense subset of its actual boundary. -/

noncomputable section
open Set Filter Metric Topology
open scoped ContinuousMap
namespace RauzyN4.TetranacciFixedWord
open BingActualFixedWordThreeColor R148ActualSphereCompactification R148ActualEuclideanBoundarySphere
open OriginalBallSide

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
private abbrev E := EuclideanSpace ℝ (Fin 3)

theorem projected_prefix_pair_iff_dense_mark_hits
    (G : Set E) (hGB : G ⊆ fixedWordBoundary) (hBG : fixedWordBoundary ⊆ closure G) :
    (∃ h : stablePlane ≃ₜ E,
      h '' closure (range projectedPrefix) = closedBall (0 : E) 1 ∧
      h '' frontier (closure (range projectedPrefix)) = sphere (0 : E) 1 ∧
      h '' interior (closure (range projectedPrefix)) = ball (0 : E) 1 ∧
      h '' (closure (range projectedPrefix))ᶜ = (closedBall (0 : E) 1)ᶜ) ↔
    ∃ (H : ℕ → E ≃ₜ E) (d : ℕ → ℝ), Summable d ∧
      (∀ n x, dist (H n x) (H (n+1) x) ≤ d n) ∧
      (∀ n x, dist ((H n).symm x) ((H (n+1)).symm x) ≤ d n) ∧
      ∀ p ∈ G, ∀ η : ℝ, 0 < η → ∃ᶠ n : ℕ in atTop, ∃ x ∈ sphere (0 : E) 1,
        dist (H n x) p < η := by
  rw [fixedWordBoundary_eq_embedding_range] at hGB hBG
  apply Iff.trans _ (BingDenseMarkStraightening.exists_straightening_iff_frequent_dense_mark_hits
    boundaryEmbedding boundaryEmbedding_isClosedEmbedding.isEmbedding G hGB hBG)
  rw [closure_projectedPrefixes_eq_planeTile, boundaryEmbedding_range]
  constructor
  · rintro ⟨h, _, hb, _, _⟩
    refine ⟨planeEuclideanHomeomorph.symm.trans h, ?_⟩
    have hcancel : planeEuclideanHomeomorph.symm '' (planeEuclideanHomeomorph '' frontier (planeTranslate 0)) =
        frontier (planeTranslate 0) := by
      rw [planeEuclideanHomeomorph.image_symm, planeEuclideanHomeomorph.injective.preimage_image]
    calc
      (planeEuclideanHomeomorph.symm.trans h) '' (planeEuclideanHomeomorph '' frontier (planeTranslate 0)) =
          h '' (planeEuclideanHomeomorph.symm '' (planeEuclideanHomeomorph '' frontier (planeTranslate 0))) :=
        (Set.image_image h planeEuclideanHomeomorph.symm _).symm
      _ = sphere (0 : E) 1 := by rw [hcancel]; exact hb
  · rintro ⟨Φ, hΦ⟩
    let h := planeEuclideanHomeomorph.trans Φ
    have hb : h '' frontier (planeTranslate 0) = sphere (0 : E) 1 :=
      (Set.image_image Φ planeEuclideanHomeomorph _).symm.trans hΦ
    exact ⟨h, same_map_original_body h hb, hb, same_map_original_interior h hb,
      same_map_original_exterior h hb⟩

end RauzyN4.TetranacciFixedWord
