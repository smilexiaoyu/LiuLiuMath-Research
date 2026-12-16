import RauzyN4.BingFiniteRelativePush
import RauzyN4.BingSphereSideFrontier
import DifferentialGeometry.Topology.PiecewiseLinear.SimplexBoundaryImage
import Mathlib.Tactic

/-!
Independent cross-stage research, 2026-11-17. NOT NATIVE VERIFIED.
Not part of the current 24-module checkpoint scope.

The source complex is the actual boundary of the tetrahedron on the four
standard coordinate vertices in Fin 4 -> Real.  Its whole carrier is
identified with the whole standard two-sphere using the already proved
NormedBall boundary homeomorphism.  No triangulation, closure-side
certificate, one-skeleton, compatible face maps, or already pushed sphere
map is an input to either existence theorem below.

The actual side-frontier theorem supplies every original sphere point
in the closure of the chosen nonempty complement component.  B12 then
pushes the full finite two-dimensional source with empty fixed set.  The
output is transported back to the original sphere parameter pointwise.

These outputs are continuous sphere maps.  They do not assert embedded
PL images, parameter-matched PL bands, chambers, or ambient homeomorphisms.
-/

noncomputable section
open Set Topology Metric Classical
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingSphereSidePush

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

abbrev Space3 := BingEuclideanSphereChart.Space3
abbrev SourceSphere := BingSourceSquareCut.SourceSphere

/-- The actual tetrahedron boundary in its barycentric coordinate space. -/
def standardSphereComplex : Geometry.SimplicialComplex ℝ (Fin 4 → ℝ) :=
  simplexBoundary (stdVertices 2) (stdVertices_affineIndependent 2)

private theorem standardSphereComplex_faces_finite :
    Finite standardSphereComplex.faces :=
  (simplexBoundary_faces_finite (stdVertices 2)
    (stdVertices_affineIndependent 2)).to_subtype

/-- Proper faces of four actual vertices have dimension at most two. -/
theorem standardSphereComplex_card_le
    (s : Finset (Fin 4 → ℝ)) (hs : s ∈ standardSphereComplex.faces) :
    s.card ≤ 3 := by
  have hs' : s ⊆ stdVertices 2 ∧ s.Nonempty ∧ s ≠ stdVertices 2 := hs
  have hlt := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨hs'.1, hs'.2.2⟩)
  rw [card_stdVertices] at hlt
  omega

/-- The two ordinary presentations of the entire standard boundary have
identical coordinates; only the nesting of the subtypes differs. -/
private def standardBoundaryHomeomorph :
    stdSimplexBoundary 3 ≃ₜ DifferentialGeometry.Simplex.boundary (Fin 4) where
  toFun x := ⟨⟨x.val, x.property.1⟩, x.property.2⟩
  invFun x := ⟨x.val.val, x.val.property, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- A concrete homeomorphism of the full source complex carrier with S².
The linear coordinates are the actual Euclidean/Pi equivalence in dimension
three, and the boundary condition is the full NormedBall boundary theorem. -/
def standardSphereComplexHomeomorph : standardSphereComplex.space ≃ₜ SourceSphere :=
  ((Homeomorph.setCongr (simplexBoundary_stdVertices_space 2)).trans
    standardBoundaryHomeomorph).trans
      (BingSimplexNormedBall.stdSimplexNormedBoundarySphereHomeomorph
        (EuclideanSpace.equiv (Fin 3) ℝ).symm)

/-- Any nonempty actual component admits a continuous approximation of
the whole original parametrized sphere, at an arbitrary positive scale.
All source coordinates, the finite two-complex, and the pushed map are
produced in the proof.  The only complement filling input is the original
whole-complement small-circle condition. -/
theorem exists_sphere_map_into_component
    (e : C(SourceSphere, Space3)) (he : IsEmbedding e)
    (a : Space3) (ha : a ∈ (range e)ᶜ)
    (hfill : BingCircleControl.SmallCircleFilling (range e)ᶜ)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ F : C(SourceSphere, Space3),
      range F ⊆ connectedComponentIn (range e)ᶜ a ∧
      ∀ q : SourceSphere, dist (F q) (e q) < epsilon := by
  letI : Finite standardSphereComplex.faces := standardSphereComplex_faces_finite
  let c := standardSphereComplexHomeomorph
  let g₀ : C(standardSphereComplex.space, Space3) := e.comp ⟨c, c.continuous⟩
  let g : (Fin 4 → ℝ) → Space3 :=
    fun x => if hx : x ∈ standardSphereComplex.space then g₀ ⟨x, hx⟩ else 0
  have hgval : ∀ x : standardSphereComplex.space, g x.val = g₀ x := by
    intro x
    simp only [g, dif_pos x.property]
  have hres : standardSphereComplex.space.domRestrict g = g₀ := by
    funext x
    exact hgval x
  have hg : ContinuousOn g standardSphereComplex.space := by
    rw [continuousOn_iff_continuous_domRestrict, hres]
    exact g₀.continuous
  have hclosure : range e ⊆ closure (connectedComponentIn (range e)ᶜ a) :=
    BingSphereSideFrontier.euclidean_range_subset_closure_component e he ha
  have hgcl : MapsTo g standardSphereComplex.space
      (closure (connectedComponentIn (range e)ᶜ a)) := by
    intro x hx
    rw [hgval ⟨x, hx⟩]
    exact hclosure ⟨c ⟨x, hx⟩, rfl⟩
  obtain ⟨f, hfU, _hffix, hfnear⟩ :=
    BingFiniteRelativePush.sphere_component_relative_push_of_closed_fixed_set
      e he a hfill standardSphereComplex standardSphereComplex_card_le
      g hg hgcl (∅ : Set (Fin 4 → ℝ)) isClosed_empty (empty_subset _)
      (by intro x hx; exact False.elim hx) hepsilon
  refine ⟨f.comp ⟨c.symm, c.symm.continuous⟩, ?_, ?_⟩
  · rintro y ⟨q, rfl⟩
    exact hfU ⟨c.symm q, rfl⟩
  · intro q
    have hnear := hfnear (c.symm q)
    rw [hgval (c.symm q)] at hnear
    change dist (f (c.symm q)) (e (c (c.symm q))) < epsilon at hnear
    change dist (f (c.symm q)) (e q) < epsilon
    simpa only [Homeomorph.apply_symm_apply] using hnear

/-- The same producer with the actual open component as its codomain. -/
theorem exists_sphere_subtype_map_into_component
    (e : C(SourceSphere, Space3)) (he : IsEmbedding e)
    (a : Space3) (ha : a ∈ (range e)ᶜ)
    (hfill : BingCircleControl.SmallCircleFilling (range e)ᶜ)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ F : C(SourceSphere, ↥(connectedComponentIn (range e)ᶜ a)),
      ∀ q : SourceSphere, dist ((F q : connectedComponentIn (range e)ᶜ a) : Space3)
        (e q) < epsilon := by
  obtain ⟨F, hFU, hnear⟩ :=
    exists_sphere_map_into_component e he a ha hfill hepsilon
  let G : C(SourceSphere, ↥(connectedComponentIn (range e)ᶜ a)) :=
    ⟨fun q => ⟨F q, hFU ⟨q, rfl⟩⟩, F.continuous.subtype_mk _⟩
  exact ⟨G, hnear⟩

end RauzyN4.BingSphereSidePush
