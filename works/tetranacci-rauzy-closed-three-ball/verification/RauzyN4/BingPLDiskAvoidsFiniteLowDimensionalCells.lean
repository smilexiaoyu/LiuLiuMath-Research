import DifferentialGeometry.Topology.PiecewiseLinear.LinkDimension
import DifferentialGeometry.Topology.PiecewiseLinear.Subcomplex
import Mathlib.Tactic

/-!
Research candidate; native elaboration and foundation audit are pending.

An actual PL two-ball cannot be covered by finitely many actual PL cells
of dimension at most one, even when the cells extend outside that ball.
The proof simultaneously triangulates the ball and all cells, then uses
an actual two-dimensional face of the restricted ball complex.
-/

noncomputable section
open Set
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingPLDiskAvoidsFiniteLowDimensionalCells

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

/-- A finite union of actual zero- and one-dimensional PL balls misses
some point of any actual PL two-ball. No containment of the cells in the
two-ball is assumed. -/
theorem exists_disk_point_outside_finite_low_dimensional_cells
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Finite ι] {D : Set E} (hD : IsPLBall 2 D)
    (dim : ι → ℕ) (cell : ι → Set E)
    (hcell : ∀ i, IsPLBall (dim i) (cell i)) (hdim : ∀ i, dim i ≤ 1) :
    ∃ x ∈ D, x ∉ ⋃ i, cell i := by
  classical
  have hnot : ¬ D ⊆ ⋃ i, cell i := by
    intro hcover
    let family : Option ι → Set E := fun i =>
      match i with
      | none => D
      | some j => cell j
    have hfamily : ∀ i, IsPolyhedron (family i) := by
      intro i
      cases i with
      | none => exact hD.isPolyhedron
      | some i => exact (hcell i).isPolyhedron
    have hall : IsPolyhedron (⋃ i, family i) := IsPolyhedron.iUnion hfamily
    obtain ⟨L, hLfin, hLspace⟩ := hall.exists_simplicialComplex
    letI : Finite L.faces := hLfin.to_subtype
    have hsub : ∀ i, family i ⊆ L.space := by
      intro i
      rw [hLspace]
      exact subset_iUnion family i
    obtain ⟨T, _hTL, hTfin, hpieces⟩ :=
      exists_isSubdivision_subcomplexes L family hfamily hsub
    letI : Finite T.faces := hTfin.to_subtype
    let A := restrict T D
    letI : Finite A.faces := (restrict_faces_finite T D).to_subtype
    have hAspace : A.space = D := restrict_space_of_eq_biUnion T D (hpieces none)
    have hAball : IsPLBall 2 A.space := hAspace.symm ▸ hD
    obtain ⟨x, hx⟩ := hAball.nonempty
    obtain ⟨s, hs, _hxs⟩ := A.mem_space_iff.mp hx
    obtain ⟨t, ht, _hst, htcard⟩ := exists_face_superset_card_eq_of_isPLBall A hAball hs
    have htt : t ∈ T.faces := (restrict_faces_subset T D) ht
    have hyt : t.centroid ℝ id ∈ openSimplex t :=
      centroid_mem_openSimplex (T.nonempty_of_mem_faces htt)
    have hyD : t.centroid ℝ id ∈ D :=
      hAspace ▸ A.convexHull_subset_space ht (openSimplex_subset_convexHull t hyt)
    obtain ⟨i, hyi⟩ := mem_iUnion.mp (hcover hyD)
    change t.centroid ℝ id ∈ family (some i) at hyi
    rw [hpieces (some i)] at hyi
    obtain ⟨u, ⟨hu, hui⟩, hyu⟩ := mem_iUnion₂.mp hyi
    have hti : convexHull ℝ (t : Set E) ⊆ cell i :=
      (convexHull_mono (Finset.coe_subset.mpr
        (face_subset_of_mem_openSimplex_of_mem_convexHull T htt hu hyt hyu))).trans hui
    let B := restrict T (cell i)
    letI : Finite B.faces := (restrict_faces_finite T (cell i)).to_subtype
    have hBspace : B.space = cell i :=
      restrict_space_of_eq_biUnion T (cell i) (hpieces (some i))
    have hBball : IsPLBall (dim i) B.space := hBspace.symm ▸ hcell i
    have hcard := card_le_of_isPLBall B hBball (show t ∈ B.faces from ⟨htt, hti⟩)
    have hbound := hdim i
    omega
  exact Set.not_subset.mp hnot

end RauzyN4.BingPLDiskAvoidsFiniteLowDimensionalCells
