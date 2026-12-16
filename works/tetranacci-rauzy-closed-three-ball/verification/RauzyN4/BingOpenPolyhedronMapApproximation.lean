import DifferentialGeometry.Topology.PiecewiseLinear.SimplicialApproximation
import Mathlib.Topology.MetricSpace.Thickening

/-!
Research candidate; native elaboration and foundation audit are pending.

A continuous map from a finite source complex into an open subset of
an actual target polyhedron admits a piecewise affine approximation
homotopic to it in that same open subset.  Compactness of the actual
old image supplies the margin before approximation.  The paid carrier
face theorem keeps every straight time segment inside the polyhedron;
no convexity of the whole target polyhedron is assumed.

This provides genuine domain-preserving approximation for a continuous
loop, including one whose image could fill a disk.  Its separate
one-dimensional image argument must still produce a missing disk point.
-/

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingOpenPolyhedronMapApproximation

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- Produce the PA map and the entire small homotopy in the original
open part of the target polyhedron, using actual carrier faces. -/
theorem exists_open_polyhedron_map_approximation
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {S V : Set F} (hS : IsPolyhedron S) (hV : IsOpen V)
    (f : E → F) (hf : ContinuousOn f K.space)
    (hmap : MapsTo f K.space (S ∩ V))
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ (g : E → F) (H : C(unitInterval × ↥K.space, ↥(S ∩ V))),
      IsPiecewiseAffineOn g K.space ∧ MapsTo g K.space (S ∩ V) ∧
      (∀ x ∈ K.space, dist (g x) (f x) < epsilon) ∧
      (∀ x : K.space, (H (0, x) : F) = f x) ∧
      (∀ x : K.space, (H (1, x) : F) = g x) ∧
      ∀ z, dist (H z : F) (f z.2) < epsilon := by
  classical
  have himage : IsCompact (f '' K.space) :=
    (isPolyhedron_space K).isCompact.image_of_continuousOn hf
  have himageV : f '' K.space ⊆ V := by
    rintro y ⟨x, hx, rfl⟩
    exact (hmap hx).2
  obtain ⟨eta, heta, hthick⟩ := himage.exists_thickening_subset_open hV himageV
  let delta : ℝ := min epsilon eta
  have hdelta : 0 < delta := lt_min hepsilon heta
  have hdeltaE : delta ≤ epsilon := min_le_left _ _
  have hdeltaV : delta ≤ eta := min_le_right _ _
  obtain ⟨L, hLfin, hLspace⟩ := hS.exists_simplicialComplex
  let _ : Finite L.faces := hLfin.to_subtype
  have hmapL : MapsTo f K.space L.space := by
    intro x hx
    exact hLspace.symm.subset (hmap hx).1
  obtain ⟨g, hg, hgL, hclose, hlineCont, hlineMap⟩ :=
    exists_isPiecewiseAffineOn_mapsTo_dist_lt K L hf hmapL hdelta
  let fK : C(↥K.space, F) := ⟨fun x => f x, hf.domRestrict⟩
  let gK : C(↥K.space, F) := ⟨fun x => g x, hg.continuousOn.domRestrict⟩
  let H₀ : C(unitInterval × ↥K.space, F) :=
    { toFun := fun z => (1 - (z.1 : ℝ)) • fK z.2 + (z.1 : ℝ) • gK z.2
      continuous_toFun :=
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (fK.continuous.comp continuous_snd)).add
          ((continuous_subtype_val.comp continuous_fst).smul
            (gK.continuous.comp continuous_snd)) }
  have hHclose (z : unitInterval × ↥K.space) : dist (H₀ z) (f z.2) < delta := by
    change (1 - (z.1 : ℝ)) • f z.2 + (z.1 : ℝ) • g z.2 ∈ ball (f z.2) delta
    exact (convex_ball (f z.2) delta) (mem_ball_self hdelta) (hclose z.2 z.2.property)
      (sub_nonneg.mpr z.1.property.2) z.1.property.1 (sub_add_cancel 1 (z.1 : ℝ))
  have hHmem (z : unitInterval × ↥K.space) : H₀ z ∈ S ∩ V := by
    have htrack : H₀ z ∈ L.space :=
      hlineMap (x := ((z.1 : ℝ), (z.2 : E))) ⟨z.1.property, z.2.property⟩
    refine ⟨hLspace.subset htrack, ?_⟩
    exact hthick (mem_thickening_iff.mpr
      ⟨f z.2, ⟨z.2, z.2.property, rfl⟩, (hHclose z).trans_le hdeltaV⟩)
  let H : C(unitInterval × ↥K.space, ↥(S ∩ V)) :=
    ⟨fun z => ⟨H₀ z, hHmem z⟩, H₀.continuous.subtype_mk hHmem⟩
  have hzero (x : K.space) : (H (0, x) : F) = f x := by
    change (1 - (0 : ℝ)) • f x + (0 : ℝ) • g x = f x
    simp
  have hone (x : K.space) : (H (1, x) : F) = g x := by
    change (1 - (1 : ℝ)) • f x + (1 : ℝ) • g x = g x
    simp
  refine ⟨g, H, hg, ?_, fun x hx => (hclose x hx).trans_le hdeltaE,
    hzero, hone, fun z => (hHclose z).trans_le hdeltaE⟩
  intro x hx
  exact hone ⟨x, hx⟩ ▸ (H (1, ⟨x, hx⟩)).property

end RauzyN4.BingOpenPolyhedronMapApproximation
