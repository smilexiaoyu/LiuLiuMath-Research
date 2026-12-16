import RauzyN4.BingAmbientShellSelection
import RauzyN4.BingPLSphereAmbientApproximants

/-! Thin the ambient stages while preserving all small-loop and image control.
All later spheres lie in a fixed tube on the boundary side of each earlier sphere. -/

noncomputable section
open Set Filter Metric Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingSeparatedAmbientApproximants
open BingPLSphereAmbientApproximants

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev S2 := ↥(sphere (0 : E) 1)

private theorem tube_in_component {B S : Set E} (hB : IsPreconnected B)
    {r : ℝ} (hr : 0 < r) (hdis : Disjoint (thickening r B) S) (b : E) (hb : b ∈ B) :
    thickening r B ⊆ connectedComponentIn Sᶜ b := by
  intro y hy
  obtain ⟨z,hz,hyz⟩ := mem_thickening_iff.mp hy
  have hconn : IsPreconnected (B ∪ ball z r) :=
    IsPreconnected.union z hz (mem_ball_self hr) hB (convex_ball z r).isPreconnected
  have havoid : B ∪ ball z r ⊆ Sᶜ := by
    intro x hx hxS
    apply Set.disjoint_left.mp hdis _ hxS
    rcases hx with hx | hx
    · exact mem_thickening_iff.mpr ⟨x,hx,by simpa using hr⟩
    · exact mem_thickening_iff.mpr ⟨z,hz,hx⟩
  exact hconn.subset_connectedComponentIn (Or.inl hb) havoid (Or.inr hyz)

/-- One fixed radius per early sphere contains all later spheres in the complementary
component containing the original boundary. The individual stages retain the same
filling radius for every requested precision. -/
def HasSeparatedAmbientApproximants (e : C(S2,E)) (B : Set E) (a : E) (ε : ℝ) : Prop :=
  ∃ (δ : ℝ) (hδε : δ ≤ ε), 0 < δ ∧ ∀ s : ℕ → ℝ, (∀ n, 0 < s n) →
    ∃ (ρ r : ℕ → ℝ) (F : ℕ → C(S2,E)) (T : ℕ → Set E) (H : ℕ → E ≃ₜ E),
      Tendsto ρ atTop (𝓝 0) ∧ (∀ n, 0 < ρ n ∧ ρ n ≤ s n) ∧
      (∀ n, AmbientSphereStage e B a ε δ (ρ n) hδε (F n) (T n) (H n)) ∧
      Pairwise (fun i j => Disjoint (T i) (T j)) ∧
      ∀ i, 0 < r i ∧ Disjoint (thickening (r i) B) (T i) ∧
        (∀ b ∈ B, thickening (r i) B ⊆ connectedComponentIn (T i)ᶜ b) ∧
        ∀ j, i < j → T j ⊆ thickening (r i) B

theorem separated_ambient_approximants_of_compact_boundary
    (e : C(S2,E)) (B : Set E) (a : E) (ε : ℝ) (hc : IsCompact B) (hp : IsPreconnected B)
    (stages : HasAmbientSphereApproximants e B a ε) :
    HasSeparatedAmbientApproximants e B a ε := by
  obtain ⟨δ,hδε,hδ,produce⟩ := stages
  refine ⟨δ,hδε,hδ,?_⟩
  intro s hs
  let η (n : ℕ) := (1/2 : ℝ)^n
  have hη (n : ℕ) : 0 < η n := by dsimp [η]; positivity
  have hz : Tendsto η atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  obtain ⟨F,T,H,data⟩ := produce η hη
  have hcompact (n : ℕ) : IsCompact (T n) := (data n).pl_sphere.isPolyhedron.isCompact
  have hdis (n : ℕ) : Disjoint (T n) B := by
    refine Set.disjoint_left.mpr fun x hx hB => ?_
    exact connectedComponentIn_subset Bᶜ a ((data n).subset_thin hx).1 hB
  have hnear (n : ℕ) : T n ⊆ thickening (η n) B := fun x hx => ((data n).subset_thin hx).2.1
  obtain ⟨k,r,hk,hbudget,hr,havoid,hlater,hpair⟩ :=
    BingAmbientShellSelection.exists_separated_subsequence_of_thickening hc hcompact hdis hnear hz hs
  refine ⟨η ∘ k,r,F ∘ k,T ∘ k,H ∘ k,hz.comp hk.tendsto_atTop,fun n => ⟨hη _, hbudget n⟩,
    fun n => data (k n), hpair, ?_⟩
  exact fun i => ⟨hr i,havoid i,tube_in_component hp (hr i) (havoid i),hlater i⟩

/-- The original Bing inputs produce mutually disjoint ambient images on the chosen side. -/
theorem exists_original_separated_ambient_approximants
    (e : C(S2,E)) (he : IsEmbedding e) (a : E) (ha : a ∈ (range e)ᶜ)
    (hf : BingCircleControl.SmallCircleFilling (range e)ᶜ) {ε : ℝ} (hε : 0 < ε) :
    HasSeparatedAmbientApproximants e (range e) a ε := by
  letI : SimplyConnectedSpace S2 := sphereTwoSimplyConnectedSpace
  exact separated_ambient_approximants_of_compact_boundary e _ a ε (isCompact_range e.continuous)
    (isConnected_range e.continuous).isPreconnected
    (exists_original_ambient_sphere_approximants e he a ha hf hε)

/-- On either side of the projected-prefix frontier, no separate filling or embedding
hypothesis is required. -/
theorem exists_fixed_word_separated_ambient_approximants
    (a : E) (ha : a ∈ BingActualFixedWordThreeColor.fixedWordBoundaryᶜ)
    {ε : ℝ} (hε : 0 < ε) :
    HasSeparatedAmbientApproximants R148ActualEuclideanBoundarySphere.boundaryEmbedding
      BingActualFixedWordThreeColor.fixedWordBoundary a ε := by
  rw [BingActualFixedWordThreeColor.fixedWordBoundary_eq_embedding_range] at ha ⊢
  exact exists_original_separated_ambient_approximants R148ActualEuclideanBoundarySphere.boundaryEmbedding
    R148ActualEuclideanBoundarySphere.boundaryEmbedding_isClosedEmbedding.isEmbedding a ha
    OriginalComplementOneULCCertified.boundary_embedding_small_circle_filling hε

end RauzyN4.BingSeparatedAmbientApproximants
