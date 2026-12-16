import RauzyN4.BingEmbeddedPLSphereThreeColorCover
import RauzyN4.BingSphereSidePush

/-!
Research candidate; native elaboration and foundation audit are pending.

The original embedded sphere alone supplies finite compact cores and
ambient open working domains in three fixed colors. The entire original
image is covered. Domains of the same color are disjoint, and every
domain is small in both ambient coordinate systems. The standard finite
source complex and its homeomorphism to the entire sphere are constructed
by the accepted tetrahedron-boundary and normed-ball source model.

This is a finite cover producer. It does not assert local pi-zero control,
simultaneous surgery compatibility, or BingSphereStraightening.
-/

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingOriginalSphereThreeColorCover

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000

private abbrev Space3 := EuclideanSpace ℝ (Fin 3)
private abbrev SourceSphere := ↥(Metric.sphere (0 : Space3) 1)

/-- From the original sphere embedding, produce the entire three-color
compact/open cover at any positive scale in both specified coordinates. -/
theorem exists_original_three_color_compact_open_cover
    (e : C(SourceSphere, Space3)) (he : IsEmbedding e) (h : Space3 ≃ₜ Space3)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ (n : ℕ) (color : Fin n → Fin 3) (C U : Fin n → Set Space3),
      (∀ i, IsCompact (C i) ∧ C i ⊆ range e ∧ C i ⊆ U i ∧
        IsOpen (U i) ∧ Metric.diam (U i) < epsilon ∧
        Metric.diam (h.symm '' U i) < epsilon ∧
        ∀ x ∈ U i, ∀ y ∈ U i,
          dist x y < epsilon ∧ dist (h.symm x) (h.symm y) < epsilon) ∧
      range e = ⋃ i, C i ∧
      ∀ i j, i ≠ j → color i = color j → Disjoint (U i) (U j) := by
  classical
  let K := BingSphereSidePush.standardSphereComplex
  letI : Finite K.faces :=
    (simplexBoundary_faces_finite (stdVertices 2)
      (stdVertices_affineIndependent 2)).to_subtype
  have hK : IsPLSphere 2 K.space := isPLSphere_simplexBoundary_std 2
  let c : K.space ≃ₜ SourceSphere := BingSphereSidePush.standardSphereComplexHomeomorph
  let g : C(K.space, Space3) := e.comp ⟨c, c.continuous⟩
  have hg : IsEmbedding g := he.comp c.isEmbedding
  have hrange : range g = range e := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨c x, rfl⟩
    · rintro ⟨q, rfl⟩
      exact ⟨c.symm q, by simp only [g, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk, Homeomorph.apply_symm_apply]⟩
  obtain ⟨n, color, C, U, hCU, hcover, hdis⟩ :=
    BingEmbeddedPLSphereThreeColorCover.exists_three_color_compact_open_cover
      K hK g hg h hepsilon
  rw [hrange] at hCU hcover
  exact ⟨n, color, C, U, hCU, hcover, hdis⟩

end RauzyN4.BingOriginalSphereThreeColorCover
