import RauzyN4.OriginalFaithfulSlabPL
import RauzyN4.OriginalFaithfulSlabProducts

/-!
An actual product of an actual finite coordinate slab is transported
to the literal slab inside the original domain.  Both boundary sets
are transported through the same coordinate chart, and the already
proved lower-face normalization supplies the pointwise marking needed
by infinite product gluing.  This module constructs the transport;
the geometric product itself is its explicit input.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalFaithfulEndSystem

open SphericalCoreDomains FiniteCapDecomposition OriginalPLSurfaceCore
open OriginalSurfaceCoreExhaustion OriginalComplementComponents
open OriginalIncompressibleEndSurfaces OriginalFaithfulTailCollar

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local instance coordinateSlabProductDecidableEq : DecidableEq R3Coordinates := Classical.decEq _

variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}
  {hp : p ∉ O} {d : System O hO p hp} {j k : ℕ} {i : Index O}

def SlabTriangulation.coordinateWithinHomeomorph (N : SlabTriangulation d j k i) :
    N.complex.space ≃ₜ d.slabWithin j k i :=
  (((coordinateChart_open p).isEmbedding.homeomorphImage N.complex.space).trans
    (Homeomorph.setCongr N.original_image)).trans
      ((Topology.IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : O → SphereThree)).homeomorphImage
        (d.slabWithin j k i)).symm

theorem SlabTriangulation.coordinateWithinHomeomorph_value
    (N : SlabTriangulation d j k i) (x : N.complex.space) :
    ((N.coordinateWithinHomeomorph x).val : SphereThree) = coordinateChart p x := by
  let e : d.slabWithin j k i ≃ₜ d.slab j k i :=
    (Topology.IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : O → SphereThree)).homeomorphImage
      (d.slabWithin j k i)
  let c : N.complex.space ≃ₜ d.slab j k i :=
    ((coordinateChart_open p).isEmbedding.homeomorphImage N.complex.space).trans
      (Homeomorph.setCongr N.original_image)
  exact congrArg Subtype.val (e.apply_symm_apply (c x))

def System.earlyCoordinateWithinHomeomorph (d : System O hO p hp)
    (j k : ℕ) (i : Index O) :
    (d.slabBoundaryComplex j k i false).space ≃ₜ d.boundaryWithin j i :=
  ((coordinateChart_open p).isEmbedding.homeomorphImage
    (d.slabBoundaryComplex j k i false).space).trans
      (d.boundaryWithinHomeomorph j i).symm

/-- The eventual geometric construction only has to produce a genuine
product in the actual finite coordinate slab.  Its whole-domain
transport and both original boundary markings are supplied here. -/
def SlabTriangulation.markedProduct_of_coordinateProduct
    (N : SlabTriangulation d j (j + 1) i)
    (q : ((d.slabBoundaryComplex j (j + 1) i false).space × SlabInterval) ≃ₜ N.complex.space)
    (hlower : range (fun z : (d.slabBoundaryComplex j (j + 1) i false).space =>
        (q (z, InfiniteProductGluing.zero) : R3Coordinates)) =
      (d.slabBoundaryComplex j (j + 1) i false).space)
    (hupper : range (fun z : (d.slabBoundaryComplex j (j + 1) i false).space =>
        (q (z, InfiniteProductGluing.one) : R3Coordinates)) =
      (d.slabBoundaryComplex j (j + 1) i true).space) : d.MarkedSlabProduct j i := by
  let e := d.earlyCoordinateWithinHomeomorph j (j + 1) i
  let w : (d.boundaryWithin j i × SlabInterval) ≃ₜ d.slabWithin j (j + 1) i :=
    ((e.symm.prodCongr (Homeomorph.refl SlabInterval)).trans q).trans
      N.coordinateWithinHomeomorph
  have endpoint (t : SlabInterval) (m : ℕ) (F : Set R3Coordinates)
      (hF : range (fun z : (d.slabBoundaryComplex j (j + 1) i false).space =>
        (q (z, t) : R3Coordinates)) = F)
      (himage : coordinateChart p '' F = d.newSurface m i) :
      range (fun z : d.boundaryWithin j i => (w (z, t)).val) = d.boundaryWithin m i := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      change ((w (z, t)).val : SphereThree) ∈ d.newSurface m i
      rw [← himage]
      refine ⟨(q (e.symm z, t) : R3Coordinates), hF.subset ⟨e.symm z, rfl⟩, ?_⟩
      exact (N.coordinateWithinHomeomorph_value (q (e.symm z, t))).symm
    · intro hx
      change (x : SphereThree) ∈ d.newSurface m i at hx
      rw [← himage] at hx
      obtain ⟨y, hy, hyx⟩ := hx
      obtain ⟨z, hz⟩ := hF.symm.subset hy
      refine ⟨e z, ?_⟩
      apply Subtype.ext
      change ((N.coordinateWithinHomeomorph (q (e.symm (e z), t))).val : SphereThree) = x.val
      rw [Homeomorph.symm_apply_apply]
      exact (N.coordinateWithinHomeomorph_value (q (z, t))).trans
        ((congrArg (coordinateChart p) hz).trans hyx)
  let a : d.BoundarySlabProduct j i := {
    product := w
    lower := endpoint InfiniteProductGluing.zero j
      (d.slabBoundaryComplex j (j + 1) i false).space hlower rfl
    upper := endpoint InfiniteProductGluing.one (j + 1)
      (d.slabBoundaryComplex j (j + 1) i true).space hupper rfl
  }
  exact a.marked

end RauzyN4.OriginalFaithfulEndSystem
