import RauzyN4.SurfaceInnermostCircleDisk

/-!
The actual seam disk and its actual larger planar disk patch for
finite intersection-circle elimination.  The larger patch meets the
whole original disk exactly in the selected circle.  The returning
arc is excluded by its original boundary anchor; other circles are
excluded by the internally selected innermost disk and compactness.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.SeamCleanDiskPatch

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

structure Data (K : Geometry.SimplicialComplex ℝ E) (Q : Set E) (C : Set (Set E)) where
  circle : Set E
  circle_mem : circle ∈ C
  disk : Set E
  parameter : (Fin 3 → ℝ) → E
  disk_product : IsPLHomeomorphOn parameter (stdSimplex ℝ (Fin 3)) disk
  disk_interior : disk ⊆ K.space \ (boundaryComplex 2 K).space
  rim : parameter '' stdSimplexBoundary 2 = circle
  disk_clean : disk ∩ Q = circle
  neighborhood : Geometry.SimplicialComplex ℝ E
  plane : Geometry.SimplicialComplex ℝ Plane
  map : Plane → E
  finite_neighborhood : neighborhood.faces.Finite
  finite_plane : plane.faces.Finite
  neighborhood_ball : IsPLBall 2 neighborhood.space
  plane_ball : IsPLBall 2 plane.space
  product : IsPLHomeomorphOn map plane.space neighborhood.space
  neighborhood_interior : neighborhood.space ⊆ K.space \ (boundaryComplex 2 K).space
  disk_subset : disk ⊆ neighborhood.space
  preimage_interior : plane.space ∩ map ⁻¹' disk ⊆ interior plane.space
  neighborhood_clean : neighborhood.space ∩ Q = circle
  neighborhood_germ : ∀ x ∈ disk, neighborhood.space ∈ 𝓝[K.space] x

/-- There is no externally supplied clean disk or neighborhood in
this constructor.  The seed disk is the actual output of the seam
circle-filling theorem, and every subsequent choice is internal. -/
theorem exists_actual_patch
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K)
    {Q H : Set E} {C : Set (Set E)}
    (hC : C.Finite) (hcircle : ∀ J ∈ C, IsPLSphere 1 J)
    (hdis : C.PairwiseDisjoint id)
    (hH : IsPreconnected H) (hHclosed : IsClosed H)
    (hHC : ∀ J ∈ C, Disjoint H J)
    (hanchor : (H ∩ (boundaryComplex 2 K).space).Nonempty)
    (hintersection : Q ∩ K.space = H ∪ ⋃₀ C)
    (hseed : ∃ J ∈ C, ∃ (R : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) R ∧ R ⊆ K.space ∧
      r '' stdSimplexBoundary 2 = J ∧ Disjoint R (boundaryComplex 2 K).space) :
    Nonempty (Data K Q C) := by
  have hHK : H ⊆ K.space := fun x hx => (hintersection.symm.subset (Or.inl hx)).2
  have hCK : ∀ J ∈ C, J ⊆ K.space := fun J hJ x hx =>
    (hintersection.symm.subset (Or.inr (mem_sUnion.mpr ⟨J, hJ, hx⟩))).2
  obtain ⟨J, hJC, R, r, hr, hRint, hRrim, hRcircles⟩ :=
    SurfaceInnermostCircleDisk.exists_actual_innermost_disk K hK hC hcircle hCK hdis hseed
  have hRH : Disjoint H R :=
    SurfaceInnermostCircleDisk.disjoint_disk_of_boundary_anchor K hK hr hRint
      hH hHK (hRrim.symm ▸ hHC J hJC) hanchor
  have hRQ : R ∩ Q = J := by
    apply Subset.antisymm
    · rintro x ⟨hxR, hxQ⟩
      rcases hintersection.subset ⟨hxQ, (hRint hxR).1⟩ with hxH | hxC
      · exact False.elim (disjoint_left.mp hRH hxH hxR)
      · exact hRcircles.subset ⟨hxC, hxR⟩
    · intro x hxJ
      have hxR := (hRcircles.symm.subset hxJ).2
      have hxQ := (hintersection.symm.subset
        (Or.inr (mem_sUnion.mpr ⟨J, hJC, hxJ⟩))).1
      exact ⟨hxR, hxQ⟩
  let Rest := H ∪ ⋃ L ∈ C \ {J}, L
  have hRest : IsClosed Rest := hHclosed.union
    ((hC.subset (sdiff_subset : C \ {J} ⊆ C)).isClosed_biUnion
      (fun L hL => (hcircle L hL.1).isPolyhedron.isClosed))
  have hRavoid : R ⊆ Restᶜ := by
    intro x hxR hxRest
    rcases hxRest with hxH | hxOther
    · exact disjoint_left.mp hRH hxH hxR
    · obtain ⟨L, hL, hxL⟩ := mem_iUnion₂.mp hxOther
      have hxJ := hRcircles.subset ⟨mem_sUnion.mpr ⟨L, hL.1, hxL⟩, hxR⟩
      have hLJ : L ≠ J := hL.2
      exact disjoint_left.mp (hdis hL.1 hJC hLJ) hxL hxJ
  obtain ⟨M, P, f, hMfin, hPfin, hM, hP, hf, hMK, hMO, hRM, hRpre, hnhds⟩ :=
    SurfaceSmallDiskNeighborhood.exists_actual_planar_neighborhood K hK
      (show IsPLBall 2 R from ⟨r, hr⟩) hRint hRest.isOpen_compl hRavoid
  have hMQ : M.space ∩ Q = J := by
    apply Subset.antisymm
    · rintro x ⟨hxM, hxQ⟩
      rcases hintersection.subset ⟨hxQ, (hMK hxM).1⟩ with hxH | hxC
      · exact False.elim (hMO hxM (Or.inl hxH))
      · obtain ⟨L, hLC, hxL⟩ := mem_sUnion.mp hxC
        by_cases hLJ : L = J
        · exact hLJ ▸ hxL
        · exact False.elim (hMO hxM
            (Or.inr (mem_iUnion₂.mpr ⟨L, ⟨hLC, hLJ⟩, hxL⟩)))
    · intro x hxJ
      have hx := hRQ.symm.subset hxJ
      exact ⟨hRM hx.1, hx.2⟩
  exact ⟨{
    circle := J
    circle_mem := hJC
    disk := R
    parameter := r
    disk_product := hr
    disk_interior := hRint
    rim := hRrim
    disk_clean := hRQ
    neighborhood := M
    plane := P
    map := f
    finite_neighborhood := hMfin
    finite_plane := hPfin
    neighborhood_ball := hM
    plane_ball := hP
    product := hf
    neighborhood_interior := hMK
    disk_subset := hRM
    preimage_interior := hRpre
    neighborhood_clean := hMQ
    neighborhood_germ := hnhds }⟩

end RauzyN4.SeamCleanDiskPatch
