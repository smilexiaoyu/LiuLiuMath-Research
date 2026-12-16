import RauzyN4.BingOriginalThreeColorKernel
import RauzyN4.TetranacciProjectedPrefixClosure
import RauzyN4.OriginalComplementOneULCCertified

/-! Apply the colored sphere construction to the projected prefixes of the actual fixed word. -/

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingActualFixedWordThreeColor
open R148ActualEuclideanBoundarySphere R148ActualSphereCompactification

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000

private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev S2 := ↥(sphere (0 : E) 1)
private abbrev inc {A B : Set E} (h : A ⊆ B) : C(↥A, ↥B) := ⟨Set.inclusion h, continuous_inclusion h⟩

/-- Frontier of the paper's projected prefix closure in the actual Euclidean chart. -/
def fixedWordBoundary : Set E :=
  frontier (planeEuclideanHomeomorph '' closure (range TetranacciFixedWord.projectedPrefix))

theorem fixedWordBoundary_eq_embedding_range : fixedWordBoundary = range boundaryEmbedding := by
  rw [fixedWordBoundary, TetranacciFixedWord.closure_projectedPrefixes_eq_planeTile]
  exact boundaryEmbedding_range_eq_frontier.symm

private abbrev thinSide (B : Set E) (F : C(S2,E)) (a : E) (η : ℝ) :=
  connectedComponentIn Bᶜ a ∩ (thickening η B \ range F)

private abbrev ThreeColorConclusion (B : Set E) (a : E) (h : E ≃ₜ E) (ε : ℝ) (hε : 0 < ε) : Prop :=
    ∃ (δ : ℝ) (hδε : δ ≤ ε / 8) (n : ℕ) (c : Fin n → Fin 3) (C W : Fin n → Set E),
      0 < δ ∧ B = ⋃ i, C i ∧
      (∀ i, IsCompact (C i) ∧ C i ⊆ W i ∧ IsOpen (W i) ∧ IsCompact (closure (W i)) ∧
        (∀ x ∈ closure (W i), ∀ y ∈ closure (W i),
          dist x y < ε / 8 ∧ dist (h.symm x) (h.symm y) < ε / 8) ∧
        ∀ O X : Set E, IsPLSphere 2 X → X ⊆ O → IsPolyhedron (X \ (W i ∩ O))) ∧
      (∀ i j, i ≠ j → c i = c j → Disjoint (closure (W i)) (closure (W j))) ∧
      (∀ p ∈ B, ∃ i, ball p δ ⊆ W i) ∧
      ∀ η : ℝ, 0 < η → ∃ (F : C(S2,E)) (T : ℕ → Set E)
        (hT : ∀ m ≤ 3, T m ⊆ thinSide B F a η),
        range F ⊆ connectedComponentIn (B)ᶜ a ∧ (∀ q, dist (F q) (boundaryEmbedding q) < η) ∧
        (∀ m ≤ 3, IsPLSphere 2 (T m) ∧ Separates (T m) (B) (range F) ∧
          (∀ x ∈ T m, ∃ q, dist x (boundaryEmbedding q) < η) ∧ (∀ q, ∃ x ∈ T m, dist (boundaryEmbedding q) x < η)) ∧
        (∀ i, ∀ γ : C(loopCircle, ↥(T ((c i).val+1) ∩ (W i ∩ thinSide B F a η))),
          ((inc (show T ((c i).val+1) ∩ (W i ∩ thinSide B F a η) ⊆ W i ∩ thinSide B F a η
              from inter_subset_right)).comp γ).Nullhomotopic → γ.Nullhomotopic) ∧
        ∀ m (hm : m ≤ 3) p (_ : p ∈ B) (γ : C(loopCircle, ↥(T m ∩ ball p δ))),
          ((inc (show T m ∩ ball p δ ⊆ thinSide B F a η ∩ ball p ε from
            fun _ hx => ⟨hT m hm hx.1, ball_subset_ball (by linarith : δ ≤ ε) hx.2⟩)).comp γ).Nullhomotopic

/-- The same three color passes on the frontier of the fixed-word prefix closure. -/
theorem exists_fixed_word_three_color_spheres
    (a : E) (ha : a ∈ fixedWordBoundaryᶜ) (h : E ≃ₜ E) {ε : ℝ} (hε : 0 < ε) :
    ThreeColorConclusion fixedWordBoundary a h ε hε := by
  rw [fixedWordBoundary_eq_embedding_range]
  have ha' : a ∈ (range boundaryEmbedding)ᶜ := by
    simpa only [fixedWordBoundary_eq_embedding_range] using ha
  exact BingOriginalThreeColorKernel.exists_original_three_color_spheres_with_uniform_fillings
    boundaryEmbedding boundaryEmbedding_isClosedEmbedding.isEmbedding a ha'
    OriginalComplementOneULCCertified.boundary_embedding_small_circle_filling h hε

end RauzyN4.BingActualFixedWordThreeColor
