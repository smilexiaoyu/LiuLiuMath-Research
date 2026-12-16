import RauzyN4.DiskSeamCoordinates
import RauzyN4.BallRelativeAmbientTransversality

/-!
The whole actual disk is put in interior general position with the
actual seam, while its prescribed boundary is fixed pointwise.  The
embedded disk stays proper in the original manifold.  The theorem does
not assert a boundary crossing at its two protected endpoints.
-/
noncomputable section

open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.DiskSeamInteriorPosition

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The coordinate ball, actual move, actual new embedded disk, and
finite actual intersection complex are all outputs. -/
theorem exists_actual_relative_disk
    (K F : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite F.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hF : IsCombinatorialManifoldWithBoundary 2 F) (hFK : F.space ⊆ K.space)
    {D : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D) (hDK : D ⊆ K.space)
    (hproper : D ∩ (boundaryComplex 3 K).space = r '' stdSimplexBoundary 2) :
    ∃ (C : DiskSeamCoordinates.Data K F D) (u : E → E)
      (I : Geometry.SimplicialComplex ℝ E3),
      IsPLHomeomorphOn u C.neighborhood.space C.neighborhood.space ∧
      EqOn u id (boundaryComplex 3 C.neighborhood).space ∧
      IsPLHomeomorphOn (u ∘ r) (stdSimplex ℝ (Fin 3)) (u '' D) ∧
      (u '' D) ⊆ K.space ∧
      (∀ t ∈ stdSimplexBoundary 2, (u ∘ r) t = r t) ∧
      (u '' D) ∩ (boundaryComplex 3 K).space = r '' stdSimplexBoundary 2 ∧
      I.faces.Finite ∧ I.space = C.chart '' ((u '' D) ∩ F.space) ∧
      I.space = (C.chart '' (u '' D)) ∩ C.modelSeam.space ∧
      ∀ x ∈ I.space, x ∉ frontier C.model →
        HasPLCrossingAt (C.chart '' (u '' D)) C.modelSeam.space x := by
  classical
  obtain ⟨C⟩ := DiskSeamCoordinates.exists_actual_coordinates K F hK hF hFK
    (show IsPLBall 2 D from ⟨r, hr⟩) hDK
  letI : Finite C.neighborhood.faces := C.neighborhood_finite.to_subtype
  letI : Finite C.trace.faces := C.trace_finite.to_subtype
  letI : Finite C.modelDisk.faces := C.modelDisk_finite.to_subtype
  letI : Finite C.modelSeam.faces := C.modelSeam_finite.to_subtype
  have hAP : C.modelDisk.space ⊆ C.model := by
    rw [C.modelDisk_space]
    rintro x ⟨y, hy, rfl⟩
    exact C.chart_pl.bijOn.mapsTo (C.disk_subset hy)
  obtain ⟨h, hh, hhP, -, hfix, -, hhA, hinterpoly, -, hcross⟩ :=
    BallRelativeAmbientTransversality.exists_actual_relative_crossing
      C.model_ball IsPolyhedron.empty C.modelDisk C.modelSeam
      C.modelDisk_ball.isCombinatorialManifoldWithBoundary C.modelSeam_manifold
      hAP (ε := 1) zero_lt_one
  have hfixB : EqOn h id (frontier C.model) := fun x hx => hfix (Or.inl hx)
  let u : E → E := Function.invFunOn C.chart C.neighborhood.space ∘ h ∘ C.chart
  have hu : IsPLHomeomorphOn u C.neighborhood.space C.neighborhood.space :=
    (C.chart_pl.trans hhP).trans C.chart_pl.symm
  have hucoord (x : E) (hx : x ∈ C.neighborhood.space) :
      C.chart (u x) = h (C.chart x) :=
    C.chart_pl.bijOn.invOn_invFunOn.2 (hhP.bijOn.mapsTo (C.chart_pl.bijOn.mapsTo hx))
  have hufix : EqOn u id (boundaryComplex 3 C.neighborhood).space := by
    intro x hx
    have hxN : x ∈ C.neighborhood.space :=
      boundaryComplex_space_subset 3 C.neighborhood hx
    have hφx : C.chart x ∈ frontier C.model :=
      C.chart_boundary.subset (mem_image_of_mem C.chart hx)
    change Function.invFunOn C.chart C.neighborhood.space (h (C.chart x)) = x
    rw [hfixB hφx]
    exact C.chart_pl.bijOn.invOn_invFunOn.1 hxN
  have huD : IsPLHomeomorphOn u D (u '' D) :=
    hu.restrict (show IsPLBall 2 D from ⟨r, hr⟩).isPolyhedron C.disk_subset
  have hnewN : u '' D ⊆ C.neighborhood.space := by
    rintro y ⟨x, hx, rfl⟩
    exact hu.bijOn.mapsTo (C.disk_subset hx)
  have hrim (t : Fin 3 → ℝ) (ht : t ∈ stdSimplexBoundary 2) :
      (u ∘ r) t = r t := by
    have hxD : r t ∈ D := hr.bijOn.mapsTo ht.1
    have hxK : r t ∈ (boundaryComplex 3 K).space :=
      (hproper.symm.subset (mem_image_of_mem r ht)).2
    exact hufix ((C.boundary_germ (r t) hxD).mpr hxK)
  have hnewproper : (u '' D) ∩ (boundaryComplex 3 K).space =
      r '' stdSimplexBoundary 2 := by
    apply Subset.antisymm
    · rintro y ⟨⟨x, hxD, rfl⟩, huyBdK⟩
      have hxN : x ∈ C.neighborhood.space := C.disk_subset hxD
      have huN : u x ∈ C.neighborhood.space := hu.bijOn.mapsTo hxN
      have huyBdN : u x ∈ (boundaryComplex 3 C.neighborhood).space :=
        inter_boundaryComplex_space_subset_of_subset K C.neighborhood hK
          C.neighborhood_ball.isCombinatorialManifoldWithBoundary
          C.neighborhood_subset ⟨huN, huyBdK⟩
      have hsame : u x = x := hu.bijOn.injOn huN hxN (hufix huyBdN)
      have hxBdK : x ∈ (boundaryComplex 3 K).space := hsame ▸ huyBdK
      rw [hsame]
      exact hproper.subset ⟨hxD, hxBdK⟩
    · rintro y ⟨t, ht, rfl⟩
      refine ⟨⟨r t, hr.bijOn.mapsTo ht.1, hrim t ht⟩, ?_⟩
      exact (hproper.symm.subset (mem_image_of_mem r ht)).2
  have hcoordimage : C.chart '' (u '' D) = h '' C.modelDisk.space := by
    rw [C.modelDisk_space, image_image, image_image]
    apply EqOn.image_eq
    intro x hx
    exact hucoord x (C.disk_subset hx)
  have htraceN : C.trace.space ⊆ C.neighborhood.space :=
    fun _ hx => (C.trace_eq.symm.subset hx).1
  have hactual : C.chart '' ((u '' D) ∩ F.space) =
      (C.chart '' (u '' D)) ∩ C.modelSeam.space := by
    rw [C.modelSeam_space]
    apply Subset.antisymm
    · rintro z ⟨x, ⟨hxD, hxF⟩, rfl⟩
      exact ⟨mem_image_of_mem C.chart hxD,
        mem_image_of_mem C.chart (C.trace_eq.subset ⟨hnewN hxD, hxF⟩)⟩
    · rintro z ⟨⟨x, hxD, rfl⟩, ⟨y, hyL, hyx⟩⟩
      have hyx' : y = x := C.chart_pl.bijOn.injOn (htraceN hyL) (hnewN hxD) hyx
      exact ⟨x, ⟨hxD, (C.trace_eq.symm.subset (hyx' ▸ hyL)).2⟩, rfl⟩
  obtain ⟨I, hIfin, hIspace⟩ := hinterpoly.exists_simplicialComplex
  have hIcoord : I.space = (C.chart '' (u '' D)) ∩ C.modelSeam.space := by
    rw [hcoordimage]
    exact hIspace
  refine ⟨C, u, I, hu, hufix, hr.trans huD, hnewN.trans C.neighborhood_subset,
    hrim, hnewproper, hIfin, hIcoord.trans hactual.symm, hIcoord, ?_⟩
  intro x hx hxB
  rw [hcoordimage]
  apply hcross x (hIspace.subset hx)
  rintro (hxB' | hxempty)
  · exact hxB hxB'
  · exact hxempty.elim

end RauzyN4.DiskSeamInteriorPosition
