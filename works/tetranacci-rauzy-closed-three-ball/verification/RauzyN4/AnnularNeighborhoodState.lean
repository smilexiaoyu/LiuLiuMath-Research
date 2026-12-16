import RauzyN4.AnnularLiftRelativeGeometry
import RauzyN4.RelativePLImageNeighborhood

/-!
The actual image-neighborhood operation on a simplicial annulus.  It
keeps the original source, map, two ends and clean strip.  Connectivity
and orientation of the new three-manifold are produced internally.
-/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularNeighborhoodState

open AnnularLiftRelativeGeometry

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

local instance finiteNeighborhoodFaces
    (K B : Geometry.SimplicialComplex ℝ E) (T : DerivedNeighborhoodTriangulation K B) :
    Finite T.complex.faces := T.finite_faces.to_subtype

/-- Intrinsic interior is preserved by inclusion of actual
same-dimensional finite PL manifolds.  No assertion about the ambient
Euclidean interior is used. -/
theorem intrinsic_interior_mono
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hL : IsCombinatorialManifoldWithBoundary 3 L) (hLK : L.space ⊆ K.space) :
    L.space \ (boundaryComplex 3 L).space ⊆
      K.space \ (boundaryComplex 3 K).space := by
  rintro x ⟨hxL, hxB⟩
  refine ⟨hLK hxL, ?_⟩
  intro hxK
  exact hxB (inter_boundaryComplex_space_subset_of_subset K L hK hL hLK ⟨hxL, hxK⟩)

/-- A newly constructed proper map in the actual image neighborhood
remains proper in its ambient manifold when its two end images are
in the ambient boundary.  The assertion covers every point of the new
map, not just points of the previous source image. -/
theorem proper_map_in_ambient_of_boundary_image
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hL : IsCombinatorialManifoldWithBoundary 3 L) (hLK : L.space ⊆ K.space)
    {X : Type*} (P Q : Set X) (f : X → E) (hmap : MapsTo f P L.space)
    (hproper : P ∩ f ⁻¹' (boundaryComplex 3 L).space = Q)
    (hend : MapsTo f Q (boundaryComplex 3 K).space) :
    P ∩ f ⁻¹' (boundaryComplex 3 K).space = Q := by
  apply Subset.antisymm
  · rintro x ⟨hx, hxb⟩
    exact hproper.subset ⟨hx,
      inter_boundaryComplex_space_subset_of_subset K L hK hL hLK ⟨hmap hx, hxb⟩⟩
  · intro x hx
    exact ⟨(hproper.superset hx).1, hend hx⟩

theorem exists_relative_neighborhood
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hor : IsOrientable 3 K)
    (J : Geometry.SimplicialComplex ℝ F) [Finite J.faces]
    (A : Geometry.SimplicialComplex ℝ (F × ℝ)) [Finite A.faces]
    (hAconn : IsConnected A.space)
    (hQ : (restrict A (J.space ×ˢ ({0, 1} : Set ℝ))).space =
      J.space ×ˢ ({0, 1} : Set ℝ))
    (φ : F × ℝ → E) (R : SimplicialAnnulusData K J A φ) :
    ∃ (B C : Geometry.SimplicialComplex ℝ E) (T : DerivedNeighborhoodTriangulation K B),
      B.faces.Finite ∧ C.faces.Finite ∧ B.faces ⊆ K.faces ∧ C.faces ⊆ B.faces ∧
      (∀ s ∈ A.faces, s.image φ ∈ B.faces) ∧
      B.space = simplicialMap A φ '' A.space ∧
      C.space = simplicialMap A φ '' (J.space ×ˢ ({0, 1} : Set ℝ)) ∧
      IsCombinatorialManifoldWithBoundary 3 T.complex ∧
      IsConnected T.complex.space ∧ IsOrientable 3 T.complex ∧
      T.complex.space ⊆ K.space ∧
      ∃ R' : SimplicialAnnulusData T.complex J A φ,
        R'.sourceCircle = R.sourceCircle ∧ R'.cleanLevel = R.cleanLevel := by
  let Q := restrict A (J.space ×ˢ ({0, 1} : Set ℝ))
  have hproper : A.space ∩ simplicialMap A φ ⁻¹' (boundaryComplex 3 K).space =
      Q.space := R.proper.trans hQ.symm
  obtain ⟨B, C, T, hBfin, hCfin, hBK, hCB, hfaces, himage, hCimage,
      hT, _, _, hproperT, _⟩ :=
    RelativePLImageNeighborhood.exists_same_source_relative_image_neighborhood K hK A Q
      (restrict_faces_subset A _) φ R.faces hproper
      (Filter.univ_mem : (univ : Set E) ∈
        𝓝ˢ[(boundaryComplex 3 K).space] (simplicialMap A φ '' Q.space))
  have hconn : IsConnected T.complex.space :=
    RelativePLImageNeighborhood.connected_relative_neighborhood K B hBK T A φ himage hAconn
  have horT : IsOrientable 3 T.complex :=
    RelativePLImageNeighborhood.orientable_relative_neighborhood K B hK hor T
  have hsub : T.complex.space ⊆ K.space :=
    T.space_eq.subset.trans (derivedNeighborhood_space_subset K B)
  let R' : SimplicialAnnulusData T.complex J A φ := {
    sourceCircle := R.sourceCircle
    space_eq := R.space_eq
    faces := fun s hs => T.faces_subset (hfaces s hs)
    proper := hproperT.trans hQ
    late_injective := R.late_injective
    ends_disjoint := R.ends_disjoint
    cleanLevel := R.cleanLevel
    clean_low := R.clean_low
    clean_high := R.clean_high
    clean_fiber := R.clean_fiber
    clean_pl := R.clean_pl
  }
  refine ⟨B, C, T, hBfin, hCfin, hBK, hCB, hfaces, himage, ?_,
    hT, hconn, horT, hsub, R', rfl, rfl⟩
  exact hCimage.trans (congrArg (fun S => simplicialMap A φ '' S) hQ)

end RauzyN4.AnnularNeighborhoodState
