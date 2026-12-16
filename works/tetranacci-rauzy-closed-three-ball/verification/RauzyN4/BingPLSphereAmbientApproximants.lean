import RauzyN4.BingActualFixedWordThreeColor
import DifferentialGeometry.Topology.PiecewiseLinear.PLSchoenflies
import Mathlib.Analysis.Convex.GaugeRescale

/-! Ambient models of the last PL spheres produced by the three color passes,
at a countable family of precisions and on one chosen complementary side. -/

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingPLSphereAmbientApproximants

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev S2 := ↥(sphere (0 : E) 1)
private abbrev inc {A B : Set E} (h : A ⊆ B) : C(↥A, ↥B) :=
  ⟨Set.inclusion h, continuous_inclusion h⟩

/-- The component selected by `a`, restricted to the chosen precision and
with the protected image removed. -/
abbrev thinSide (B : Set E) (F : C(S2,E)) (a : E) (η : ℝ) : Set E :=
  connectedComponentIn Bᶜ a ∩ (thickening η B \ range F)

/-- An ambient homeomorphism taking the round sphere onto a given PL sphere. -/
theorem exists_ambient_homeomorph_image_unit_sphere {X : Set E} (hX : IsPLSphere 2 X) :
    ∃ H : E ≃ₜ E, H '' sphere (0 : E) 1 = X := by
  obtain ⟨V, G, hV, hcard, _, hfront, _⟩ :=
    hX.isSimplyEmbedded.2 univ convex_univ isOpen_univ (subset_univ X)
  have hball := (hasPushProperty_convexHull_simplex V hV hcard).1
  obtain ⟨R, _, _, hR⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (convex_convexHull ℝ (V : Set E)) hball.interior_nonempty hball.isPolyhedron.isCompact.isBounded
  let A := G.trans R
  have hA : A '' X = sphere (0 : E) 1 := by
    calc
      A '' X = R '' (G '' X) := (Set.image_image R G X).symm
      _ = sphere (0 : E) 1 := by rw [hfront, hR]
  refine ⟨A.symm, ?_⟩
  rw [← hA, A.image_symm, A.injective.preimage_image]

/-- Data carried by one terminal sphere, including the ambient filling
property at every centre on the embedded boundary. -/
structure AmbientSphereStage (e : C(S2,E)) (B : Set E) (a : E) (ε δ η : ℝ)
    (hδε : δ ≤ ε) (F : C(S2,E)) (T : Set E) (H : E ≃ₜ E) : Prop where
  sphere_image : H '' sphere (0 : E) 1 = T
  pl_sphere : IsPLSphere 2 T
  subset_thin : T ⊆ thinSide B F a η
  protected_side : range F ⊆ connectedComponentIn Bᶜ a
  protected_close : ∀ q, dist (F q) (e q) < η
  separates : Separates T B (range F)
  sphere_near_boundary : ∀ x ∈ T, ∃ q, dist x (e q) < η
  boundary_near_sphere : ∀ q, ∃ x ∈ T, dist (e q) x < η
  fills : ∀ p ∈ B, ∀ γ : C(loopCircle, ↥(T ∩ ball p δ)),
    ((inc (show T ∩ ball p δ ⊆ thinSide B F a η ∩ ball p ε from
      fun _ hx => ⟨subset_thin hx.1, ball_subset_ball hδε hx.2⟩)).comp γ).Nullhomotopic

/-- One filling radius works for every countable choice of positive precisions. -/
def HasAmbientSphereApproximants (e : C(S2,E)) (B : Set E) (a : E) (ε : ℝ) : Prop :=
  ∃ (δ : ℝ) (hδε : δ ≤ ε), 0 < δ ∧ ∀ η : ℕ → ℝ, (∀ n, 0 < η n) →
    ∃ (F : ℕ → C(S2,E)) (T : ℕ → Set E) (H : ℕ → (E ≃ₜ E)),
      ∀ n, AmbientSphereStage e B a ε δ (η n) hδε (F n) (T n) (H n)

/-- The final sphere of each three-color construction gives a two-sided
metric approximation with an ambient homeomorphism and uniform local fillings. -/
theorem exists_original_ambient_sphere_approximants
    (e : C(S2,E)) (he : IsEmbedding e) (a : E) (ha : a ∈ (range e)ᶜ)
    (hfill : BingCircleControl.SmallCircleFilling (range e)ᶜ) {ε : ℝ} (hε : 0 < ε) :
    HasAmbientSphereApproximants e (range e) a ε := by
  classical
  obtain ⟨δ, hδ, _, _, _, _, hpos, _, _, _, _, run⟩ :=
    BingOriginalThreeColorKernel.exists_original_three_color_spheres_with_uniform_fillings
      e he a ha hfill (Homeomorph.refl E) hε
  have hδε : δ ≤ ε := by linarith
  refine ⟨δ, hδε, hpos, ?_⟩
  intro η hη
  have one (n : ℕ) : ∃ (F : C(S2,E)) (T : Set E) (H : E ≃ₜ E),
      AmbientSphereStage e (range e) a ε δ (η n) hδε F T H := by
    obtain ⟨F, U, hU, hF, hnear, hstages, _, hloop⟩ := run (η n) (hη n)
    obtain ⟨hPL, hsep, hforward, hbackward⟩ := hstages 3 (by decide)
    obtain ⟨H, hH⟩ := exists_ambient_homeomorph_image_unit_sphere hPL
    refine ⟨F, U 3, H, ?_⟩
    exact {
      sphere_image := hH
      pl_sphere := hPL
      subset_thin := hU 3 (by decide)
      protected_side := hF
      protected_close := hnear
      separates := hsep
      sphere_near_boundary := hforward
      boundary_near_sphere := hbackward
      fills := fun p hp γ => hloop 3 (by decide) p hp γ
    }
  choose F T H hstage using one
  exact ⟨F, T, H, hstage⟩

/-- Specialization to the frontier of the projected prefixes of the fixed word. -/
theorem exists_fixed_word_ambient_sphere_approximants
    (a : E) (ha : a ∈ BingActualFixedWordThreeColor.fixedWordBoundaryᶜ)
    {ε : ℝ} (hε : 0 < ε) :
    HasAmbientSphereApproximants R148ActualEuclideanBoundarySphere.boundaryEmbedding
      BingActualFixedWordThreeColor.fixedWordBoundary a ε := by
  rw [BingActualFixedWordThreeColor.fixedWordBoundary_eq_embedding_range] at ha ⊢
  exact exists_original_ambient_sphere_approximants R148ActualEuclideanBoundarySphere.boundaryEmbedding
    R148ActualEuclideanBoundarySphere.boundaryEmbedding_isClosedEmbedding.isEmbedding a ha
    OriginalComplementOneULCCertified.boundary_embedding_small_circle_filling hε

/-- The two directed estimates enter the ambient image limit with the same stage maps. -/
theorem exists_ambient_images_for_limit
    (e : C(S2,E)) (he : IsEmbedding e) (a : E) (ha : a ∈ (range e)ᶜ)
    (hfill : BingCircleControl.SmallCircleFilling (range e)ᶜ)
    (η : ℕ → ℝ) (hη : ∀ n, 0 < η n) :
    ∃ H : ℕ → E ≃ₜ E,
      (∀ n, IsPLSphere 2 ((H n) '' sphere (0 : E) 1) ∧
        (H n) '' sphere (0 : E) 1 ⊆ connectedComponentIn (range e)ᶜ a) ∧
      (∀ n, ∀ x ∈ sphere (0 : E) 1, ∃ y ∈ range e, dist (H n x) y ≤ η n) ∧
      (∀ n, ∀ y ∈ range e, ∃ x ∈ sphere (0 : E) 1, dist (H n x) y ≤ η n) := by
  obtain ⟨_, _, _, chooseStages⟩ :=
    exists_original_ambient_sphere_approximants e he a ha hfill (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨F,T,H,stage⟩ := chooseStages η hη
  refine ⟨H, ?_, ?_, ?_⟩
  · intro n
    rw [(stage n).sphere_image]
    exact ⟨(stage n).pl_sphere, fun x hx => ((stage n).subset_thin hx).1⟩
  · intro n x hx
    have hmem : H n x ∈ T n := (stage n).sphere_image ▸ mem_image_of_mem (H n) hx
    obtain ⟨q,hq⟩ := (stage n).sphere_near_boundary (H n x) hmem
    exact ⟨e q, mem_range_self q, hq.le⟩
  · rintro n _ ⟨q,rfl⟩
    obtain ⟨y,hy,hd⟩ := (stage n).boundary_near_sphere q
    rw [← (stage n).sphere_image] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    exact ⟨x,hx,(dist_comm (e q) (H n x)) ▸ hd.le⟩

end RauzyN4.BingPLSphereAmbientApproximants
