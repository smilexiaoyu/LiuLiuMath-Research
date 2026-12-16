import RauzyN4.BingSeparatingPLRadial
import RauzyN4.BingOriginalSeparatingStage
import RauzyN4.BingActualSphereSimplicialMap

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.LocalDegree DifferentialGeometry.Homology
open scoped ContinuousMap

namespace RauzyN4.BingOriginalLabelDegree
open BingOriginalSphereRetraction BingOriginalSeparatingStage R148ActualEuclideanBoundarySphere
open BingActualSphereSimplicialMap BingR148PullbackFaces

set_option autoImplicit false
set_option maxHeartbeats 1000000

def sphereChart {a : E} {δ : ℝ} (s : SeparatingStage a δ) : S2 ≃ₜ s.P.space :=
  ((s.pl_sphere.choose_spec.homeomorph.symm.trans
    (Homeomorph.setCongr (simplexBoundary_stdVertices_space 2).symm)).trans
      BingSphereSidePush.standardSphereComplexHomeomorph).symm

def normalizeAt (a : E) : C(↥({a}ᶜ : Set E), S2) :=
  BingSeparatingPLRadial.radial _ a (by simp)

def boundaryRadial {a : E} (ha : a ∈ euclideanInside) : C(S2,S2) :=
  (normalizeAt a).comp
    ⟨fun p => ⟨e p, fun hp => by
      have haE : a ∉ range e := boundaryEmbedding_range.symm ▸ actualComplementPair.left_subset_compl ha
      exact haE ⟨p,hp⟩⟩, e.continuous.subtype_mk _⟩

/-- Normalize the specified straight homotopy in the complement of the same
original anchor, then transport by any parametrization of this particular P. -/
def pullingRadialHomotopy {a : E} {δ : ℝ} (s : SeparatingStage a δ) (p : S2 ≃ₜ s.P.space) :
    ((BingSeparatingPLRadial.radial s.P.space a s.anchor_out).comp (p : C(S2,s.P.space))).Homotopy
      ((boundaryRadial s.anchor_inside).comp (s.toStage.label.comp (p : C(S2,s.P.space)))) :=
  ((ContinuousMap.Homotopy.refl (normalizeAt a)).comp s.puncturedHomotopy).compContinuousMap
    (p : C(S2,s.P.space))

/-- On the original boundary the radial factors multiply to the actual PL
linking degree. Both factors act by a unit of Z. -/
theorem original_degrees {a : E} {δ : ℝ} (s : SeparatingStage a δ) (p : S2 ≃ₜ s.P.space) :
    let R := (BingSeparatingPLRadial.radial s.P.space a s.anchor_out).comp (p : C(S2,s.P.space))
    let L := s.toStage.label.comp (p : C(S2,s.P.space))
    let B := boundaryRadial s.anchor_inside
    euclideanSphereDegree R = euclideanSphereDegree B * euclideanSphereDegree L ∧
      IsUnit (euclideanSphereDegree B) ∧ IsUnit (euclideanSphereDegree L) := by
  dsimp only
  have h := euclideanSphereDegree_eq_of_homotopy (pullingRadialHomotopy s p)
  rw [euclideanSphereDegree_comp] at h
  have hunit := BingSeparatingPLRadial.radial_degree_isUnit s.pl_sphere s.anchor_out s.bounded p
  rw [h] at hunit
  exact ⟨h,isUnit_of_mul_isUnit_left hunit,isUnit_of_mul_isUnit_right hunit⟩

theorem finite_degree {a : E} {δ : ℝ} (s : SeparatingStage a δ) {A : AdjacentFaces}
    (D : Approximation s.toStage A s.toStage.label) (p : S2 ≃ₜ s.P.space) :
    let Q := D.q.comp (p : C(S2,s.P.space))
    let L := s.toStage.label.comp (p : C(S2,s.P.space))
    euclideanSphereDegree Q = euclideanSphereDegree L ∧
      (euclideanSphereDegree Q = 1 ∨ euclideanSphereDegree Q = -1) := by
  have he := euclideanSphereDegree_eq_of_homotopy (D.comparison.compContinuousMap (p : C(S2,s.P.space)))
  exact ⟨he.symm, he ▸ Int.isUnit_iff.mp (original_degrees s p).2.2⟩

theorem finite_not_nullhomotopic {a : E} {δ : ℝ} (s : SeparatingStage a δ) {A : AdjacentFaces}
    (D : Approximation s.toStage A s.toStage.label) : ¬ D.q.Nullhomotopic := by
  rintro ⟨b,⟨H⟩⟩
  let p := sphereChart s
  have h0 := euclideanSphereDegree_eq_of_homotopy (H.compContinuousMap (p : C(S2,s.P.space)))
  change euclideanSphereDegree (D.q.comp (p : C(S2,s.P.space))) =
    euclideanSphereDegree (ContinuousMap.const S2 b) at h0
  rw [euclideanSphereDegree_const] at h0
  rcases (finite_degree s D p).2 with h | h <;> omega

/-- The generator of top reduced integral homology for this parametrized actual
label is sent exactly to itself or its additive inverse. -/
theorem original_label_generator {a : E} {δ : ℝ} (s : SeparatingStage a δ) (p : S2 ≃ₜ s.P.space) :
    let L := s.toStage.label.comp (p : C(S2,s.P.space))
    let g := euclideanSphereTopGenerator 2
    reducedSingularHomologyMap (ModuleCat.of ℤ ℤ) (TopCat.ofHom L) 2 g = g ∨
      reducedSingularHomologyMap (ModuleCat.of ℤ ℤ) (TopCat.ofHom L) 2 g = -g := by
  dsimp only
  rw [euclideanSphereDegree_generator]
  rcases Int.isUnit_iff.mp (original_degrees s p).2.2 with h | h
  · exact Or.inl (by rw [h, one_zsmul])
  · exact Or.inr (by rw [h, neg_one_zsmul])

end RauzyN4.BingOriginalLabelDegree
