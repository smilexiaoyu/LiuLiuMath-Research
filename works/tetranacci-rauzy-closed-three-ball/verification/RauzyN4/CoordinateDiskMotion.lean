import RauzyN4.DiskSeamCoordinates

/-!
An actual motion of the derived Euclidean ball is transported to the
original manifold.  The whole prescribed rim is fixed pointwise, and
the finite one-manifold of intersections is transported with its exact
two-point boundary.  No original-space motion or new properness is
assumed.
-/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.CoordinateDiskMotion

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "E3" => EuclideanSpace ℝ (Fin 3)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
local instance : DecidableEq E := Classical.decEq _
local instance : DecidableEq E3 := Classical.decEq _

structure Data (K F : Geometry.SimplicialComplex ℝ E) (Q : Set E)
    (r : (Fin 3 → ℝ) → E) (C : DiskSeamCoordinates.Data K F Q) (h : E3 → E3) where
  map : E → E
  pl : IsPLHomeomorphOn map C.neighborhood.space C.neighborhood.space
  fixed : EqOn map id (boundaryComplex 3 C.neighborhood).space
  coordinate : ∀ x ∈ C.neighborhood.space, C.chart (map x) = h (C.chart x)
  embedding : IsPLHomeomorphOn (map ∘ r) (stdSimplex ℝ (Fin 3)) (map '' Q)
  subset_neighborhood : map '' Q ⊆ C.neighborhood.space
  subset : map '' Q ⊆ K.space
  rim : ∀ t ∈ stdSimplexBoundary 2, (map ∘ r) t = r t
  proper : (map '' Q) ∩ (boundaryComplex 3 K).space = r '' stdSimplexBoundary 2
  coordinate_image : C.chart '' (map '' Q) = h '' (C.chart '' Q)
  intersection_image : C.chart '' ((map '' Q) ∩ F.space) =
    (h '' (C.chart '' Q)) ∩ C.modelSeam.space

theorem exists_actual_motion
    (K F : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite F.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    {Q : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) Q)
    (hproper : Q ∩ (boundaryComplex 3 K).space = r '' stdSimplexBoundary 2)
    (C : DiskSeamCoordinates.Data K F Q) (h : E3 → E3)
    (hh : IsPLHomeomorphOn h C.model C.model)
    (hfix : EqOn h id (frontier C.model)) : Nonempty (Data K F Q r C h) := by
  letI : Finite C.neighborhood.faces := C.neighborhood_finite.to_subtype
  letI : Finite C.trace.faces := C.trace_finite.to_subtype
  let u : E → E := Function.invFunOn C.chart C.neighborhood.space ∘ h ∘ C.chart
  have hu : IsPLHomeomorphOn u C.neighborhood.space C.neighborhood.space :=
    (C.chart_pl.trans hh).trans C.chart_pl.symm
  have hcoord (x : E) (hx : x ∈ C.neighborhood.space) :
      C.chart (u x) = h (C.chart x) :=
    C.chart_pl.bijOn.invOn_invFunOn.2 (hh.bijOn.mapsTo (C.chart_pl.bijOn.mapsTo hx))
  have hufix : EqOn u id (boundaryComplex 3 C.neighborhood).space := by
    intro x hx
    have hxN := boundaryComplex_space_subset 3 C.neighborhood hx
    change Function.invFunOn C.chart C.neighborhood.space (h (C.chart x)) = x
    rw [hfix (C.chart_boundary.subset (mem_image_of_mem C.chart hx))]
    exact C.chart_pl.bijOn.invOn_invFunOn.1 hxN
  have huQ : IsPLHomeomorphOn u Q (u '' Q) :=
    hu.restrict (show IsPLBall 2 Q from ⟨r, hr⟩).isPolyhedron C.disk_subset
  have hnewN : u '' Q ⊆ C.neighborhood.space := by
    rintro y ⟨x, hx, rfl⟩
    exact hu.bijOn.mapsTo (C.disk_subset hx)
  have hrim (t : Fin 3 → ℝ) (ht : t ∈ stdSimplexBoundary 2) :
      (u ∘ r) t = r t := by
    have hxQ : r t ∈ Q := hr.bijOn.mapsTo ht.1
    have hxB : r t ∈ (boundaryComplex 3 K).space :=
      (hproper.symm.subset (mem_image_of_mem r ht)).2
    exact hufix ((C.boundary_germ (r t) hxQ).mpr hxB)
  have hnewproper : (u '' Q) ∩ (boundaryComplex 3 K).space =
      r '' stdSimplexBoundary 2 := by
    apply Subset.antisymm
    · rintro y ⟨⟨x, hxQ, rfl⟩, huyBdK⟩
      have hxN := C.disk_subset hxQ
      have huN := hu.bijOn.mapsTo hxN
      have huyBdN : u x ∈ (boundaryComplex 3 C.neighborhood).space :=
        inter_boundaryComplex_space_subset_of_subset K C.neighborhood hK
          C.neighborhood_ball.isCombinatorialManifoldWithBoundary
          C.neighborhood_subset ⟨huN, huyBdK⟩
      have hsame : u x = x := hu.bijOn.injOn huN hxN (hufix huyBdN)
      have hxBdK : x ∈ (boundaryComplex 3 K).space := hsame ▸ huyBdK
      rw [hsame]
      exact hproper.subset ⟨hxQ, hxBdK⟩
    · rintro y ⟨t, ht, rfl⟩
      exact ⟨⟨r t, hr.bijOn.mapsTo ht.1, hrim t ht⟩,
        (hproper.symm.subset (mem_image_of_mem r ht)).2⟩
  have hcoordimage : C.chart '' (u '' Q) = h '' (C.chart '' Q) := by
    rw [image_image, image_image]
    exact EqOn.image_eq fun x hx => hcoord x (C.disk_subset hx)
  have htraceN : C.trace.space ⊆ C.neighborhood.space :=
    C.trace_eq.symm.subset.trans inter_subset_left
  have hactual : C.chart '' ((u '' Q) ∩ F.space) =
      (C.chart '' (u '' Q)) ∩ C.modelSeam.space := by
    rw [C.modelSeam_space]
    apply Subset.antisymm
    · rintro z ⟨x, ⟨hxQ, hxF⟩, rfl⟩
      exact ⟨mem_image_of_mem C.chart hxQ,
        mem_image_of_mem C.chart (C.trace_eq.subset ⟨hnewN hxQ, hxF⟩)⟩
    · rintro z ⟨⟨x, hxQ, rfl⟩, ⟨y, hyL, hyx⟩⟩
      have hyx' : y = x := C.chart_pl.bijOn.injOn (htraceN hyL) (hnewN hxQ) hyx
      exact ⟨x, ⟨hxQ, (C.trace_eq.symm.subset (hyx' ▸ hyL)).2⟩, rfl⟩
  exact ⟨{
    map := u
    pl := hu
    fixed := hufix
    coordinate := hcoord
    embedding := hr.trans huQ
    subset_neighborhood := hnewN
    subset := hnewN.trans C.neighborhood_subset
    rim := hrim
    proper := hnewproper
    coordinate_image := hcoordimage
    intersection_image := hactual.trans (by rw [hcoordimage]) }⟩

/-- The one-manifold and its two endpoints are the actual original
intersection, rather than an abstract isomorphic curve. -/
theorem Data.exists_actual_intersection
    {K F : Geometry.SimplicialComplex ℝ E} {Q : Set E}
    {r : (Fin 3 → ℝ) → E} {C : DiskSeamCoordinates.Data K F Q} {h : E3 → E3}
    (D : Data K F Q r C h)
    (I : Geometry.SimplicialComplex ℝ E3) [Finite I.faces]
    (hI : IsCombinatorialManifoldWithBoundary 1 I)
    (hspace : I.space = (h '' (C.chart '' Q)) ∩ C.modelSeam.space)
    {x y : E} (hx : x ∈ C.neighborhood.space) (hy : y ∈ C.neighborhood.space)
    (hboundary : (boundaryComplex 1 I).space = {C.chart x, C.chart y}) :
    ∃ J : Geometry.SimplicialComplex ℝ E,
      J.faces.Finite ∧ J.space = (D.map '' Q) ∩ F.space ∧
      IsCombinatorialManifoldWithBoundary 1 J ∧
      (boundaryComplex 1 J).space = {x, y} := by
  let inv : E3 → E := Function.invFunOn C.chart C.neighborhood.space
  have hIactual : I.space = C.chart '' ((D.map '' Q) ∩ F.space) :=
    hspace.trans D.intersection_image.symm
  have hIN : I.space ⊆ C.model := by
    rw [hIactual]
    rintro z ⟨a, ha, rfl⟩
    exact C.chart_pl.bijOn.mapsTo (D.subset_neighborhood ha.1)
  have hi : IsPLHomeomorphOn inv I.space (inv '' I.space) :=
    C.chart_pl.symm.restrict (isPolyhedron_space I) hIN
  have himage : inv '' I.space = (D.map '' Q) ∩ F.space := by
    rw [hIactual, image_image]
    change (inv ∘ C.chart) '' ((D.map '' Q) ∩ F.space) = (D.map '' Q) ∩ F.space
    have heq : EqOn (inv ∘ C.chart) id ((D.map '' Q) ∩ F.space) :=
      fun a ha => C.chart_pl.bijOn.invOn_invFunOn.1 (D.subset_neighborhood ha.1)
    rw [heq.image_eq, image_id]
  have hpoly : IsPolyhedron (inv '' I.space) :=
    (isPolyhedron_space I).image_of_isPiecewiseAffineOn hi.isPiecewiseAffineOn hi.bijOn.injOn
  obtain ⟨J, hJfin, hJspace⟩ := hpoly.exists_simplicialComplex
  letI : Finite J.faces := hJfin.to_subtype
  have hiJ : IsPLHomeomorphOn inv I.space J.space := hJspace.symm ▸ hi
  refine ⟨J, hJfin, hJspace.trans himage, hI.of_isPLHomeomorphOn hiJ, ?_⟩
  rw [boundaryComplex_space_of_isPLHomeomorphOn I J hI hiJ, hboundary,
    image_pair]
  change {Function.invFunOn C.chart C.neighborhood.space (C.chart x),
    Function.invFunOn C.chart C.neighborhood.space (C.chart y)} = {x, y}
  rw [C.chart_pl.bijOn.invOn_invFunOn.1 hx,
    C.chart_pl.bijOn.invOn_invFunOn.1 hy]

end RauzyN4.CoordinateDiskMotion
