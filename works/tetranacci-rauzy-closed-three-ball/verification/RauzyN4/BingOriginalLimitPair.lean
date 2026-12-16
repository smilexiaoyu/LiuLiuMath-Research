import RauzyN4.BingActualProtectedRows
import RauzyN4.BingReconstructionCompactness
import RauzyN4.BingTetrahedralPaperBridge

noncomputable section
open Set Metric Topology Filter
open scoped ContinuousMap
namespace RauzyN4.BingOriginalLimitPair

open BingRadialSuccessor (E A S2)
open BingActualProtectedRows (ProtectedRow)
open BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere R148ActualSphereCompactification
open TetranacciFixedWord
open BingOriginalDenseMarks (mark sphereParameter denseRange_sphereParameter)

set_option autoImplicit false
set_option Elab.async false

/-- The fixed dense sequence already determines the entire limiting boundary
parametrization, once a continuous ambient limit exists. -/
theorem all_parameters (H : E ≃ₜ E) (marks : ∀ i, H (sphereParameter i : E) = (mark i : E)) :
    ∀ p : S2, H (p : E) = boundaryEmbedding p := by
  have eq : (fun p : S2 => H (p : E)) = (boundaryEmbedding : S2 → E) :=
    denseRange_sphereParameter.equalizer (H.continuous.comp continuous_subtype_val)
      boundaryEmbedding.continuous (funext marks)
  exact congrFun eq

/-- Only the two common incoming moduli on the original paid work ball are
additional hypotheses. One subsequence and one ambient map give all four
literal projected-prefix images. -/
theorem projected_prefix_of_two_moduli {T D : ℕ → Set E} {B : Set E} {H₀ : E ≃ₜ E} {tail : ℝ}
    (rows : (n : ℕ) → ProtectedRow T D B H₀ tail n) (compact : IsCompact B)
    (enclose : euclideanTile ⊆ interior B)
    (forward : UniformEquicontinuous (fun (n : ℕ) (x : H₀ ⁻¹' B) => (rows n).toRow.incoming x))
    (inverse : UniformEquicontinuous (fun (n : ℕ) (x : B) => (rows n).toRow.incoming.symm x)) :
    ∃ (σ : ℕ → ℕ) (H : E ≃ₜ E), StrictMono σ ∧
      TendstoUniformly (fun n x => (rows (σ n)).toRow.final x) H atTop ∧
      TendstoUniformly (fun n x => (rows (σ n)).toRow.final.symm x) H.symm atTop ∧
      (∀ p : S2, H (p : E) = boundaryEmbedding p) ∧
      let Φ := planeEuclideanHomeomorph.trans H.symm
      Φ '' closure (range projectedPrefix) = closedBall (0 : E) 1 ∧
      Φ '' frontier (closure (range projectedPrefix)) = sphere (0 : E) 1 ∧
      Φ '' interior (closure (range projectedPrefix)) = ball (0 : E) 1 ∧
      Φ '' (closure (range projectedPrefix))ᶜ = (closedBall (0 : E) 1)ᶜ := by
  have windows (n : ℕ) : (⋃ i, (rows n).U i) ⊆ B :=
    (iUnion_subset ((rows n).windows_in_work_ball enclose)).trans interior_subset
  obtain ⟨σ,H,strict,lim,limInv,image,marks⟩ :=
    BingReconstructionCompactness.reconstruct_original_rows_of_incoming_moduli
      (fun n => (rows n).toRow) compact Subset.rfl windows forward inverse
  have rev : H.symm '' fixedWordBoundary = A := by
    rw [← image,H.image_symm,H.preimage_image]
  let Φ := planeEuclideanHomeomorph.trans H.symm
  have fr : Φ '' frontier (planeTranslate 0) = sphere (0 : E) 1 := by
    change (H.symm ∘ planeEuclideanHomeomorph) '' frontier (planeTranslate 0) = _
    rw [fixedWordBoundary_eq_embedding_range,boundaryEmbedding_range] at rev
    rw [Set.image_comp]
    exact rev
  refine ⟨σ,H,strict,lim,limInv,all_parameters H marks,?_⟩
  rw [closure_projectedPrefixes_eq_planeTile]
  exact ⟨OriginalBallSide.same_map_original_body Φ fr,fr,
    OriginalBallSide.same_map_original_interior Φ fr,OriginalBallSide.same_map_original_exterior Φ fr⟩

end RauzyN4.BingOriginalLimitPair
