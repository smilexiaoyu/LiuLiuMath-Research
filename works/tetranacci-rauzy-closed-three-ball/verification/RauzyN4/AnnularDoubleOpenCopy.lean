import RauzyN4.AnnularDoubleModel

/-!
The open side of the actual second copy in the actual closed double.
Its boundary is computed by the paid frontier theorem for the double,
so the open target region used by clean-cap surgery is produced here.
The whole copy itself is not asserted to be open.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularDoubleOpenCopy
open AnnularDoubleModel

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The carrier used by the actual inclusion is the literal second
glued copy, viewed as a subset of the double. -/
theorem copyCarrier_eq_preimage_glued₂
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces] :
    copyCarrier N =
      ((↑) : (double 3 N).space → E × E × ℝ) ⁻¹'
        (glued₂ N (boundaryComplex 3 N) id).space := by
  unfold copyCarrier
  rw [(inclusion_isPLHomeomorphOn N).image_eq]

/-- The frontier is computed in the actual double, rather than in its
larger ambient vector space. -/
theorem frontier_copyCarrier_eq_boundaryWall
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) :
    frontier (copyCarrier N) = boundaryWall N := by
  rw [copyCarrier_eq_preimage_glued₂]
  exact frontier_preimage_glued₂_space_in_double (n := 1) N hN

/-- Removing the actual boundary wall leaves exactly the open interior
of the second copy in the double. -/
theorem copyCarrier_sdiff_boundaryWall_eq_interior
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) :
    copyCarrier N \ boundaryWall N = interior (copyCarrier N) := by
  rw [← frontier_copyCarrier_eq_boundaryWall N hN]
  apply Subset.antisymm
  · intro x hx
    by_contra hxi
    exact hx.2 ⟨subset_closure hx.1, hxi⟩
  · intro x hx
    exact ⟨interior_subset hx, fun hxf => hxf.2 hx⟩

theorem isOpen_copyCarrier_sdiff_boundaryWall
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) :
    IsOpen (copyCarrier N \ boundaryWall N) := by
  rw [copyCarrier_sdiff_boundaryWall_eq_interior N hN]
  exact isOpen_interior

/-- All target-region facts required by the clean-cap producer are
internal consequences of the actual double construction. -/
theorem open_copy_data
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) :
    IsOpen (copyCarrier N \ boundaryWall N) ∧
      copyCarrier N \ boundaryWall N ⊆ copyCarrier N ∧
      Disjoint (copyCarrier N \ boundaryWall N) (boundaryWall N) := by
  refine ⟨isOpen_copyCarrier_sdiff_boundaryWall N hN, Set.sdiff_subset, ?_⟩
  exact Set.disjoint_left.mpr fun x hx hxb => hx.2 hxb

/-- Pointwise properness puts every source-interior value into the
constructed open side.  This applies directly to the actual whole
finite-surface map, and hence to every clean disk in its interior. -/
theorem image_interior_subset_open_copy
    (N : Geometry.SimplicialComplex ℝ E)
    {X : Type*} [TopologicalSpace X] {P : Set X}
    {f : X → (double 3 N).space}
    (hcopy : MapsTo f P (copyCarrier N))
    (hproper : P ∩ f ⁻¹' boundaryWall N = frontier P) :
    f '' interior P ⊆ copyCarrier N \ boundaryWall N := by
  rintro y ⟨x, hx, rfl⟩
  refine ⟨hcopy (interior_subset hx), ?_⟩
  intro hxb
  have hxf : x ∈ frontier P := hproper.subset ⟨interior_subset hx, hxb⟩
  exact hxf.2 hx

/-- The actual image-control conclusion of a cap replacement keeps the
new map in the same original copy when its cap region is the open side
constructed above. -/
theorem mapsTo_copy_of_image_control
    (N : Geometry.SimplicialComplex ℝ E)
    {X Y : Type*} {P : Set X} {Q : Set Y}
    {f : X → (double 3 N).space} {g : Y → (double 3 N).space}
    (hcopy : MapsTo f P (copyCarrier N))
    (himage : g '' Q ⊆ f '' P ∪ (copyCarrier N \ boundaryWall N)) :
    MapsTo g Q (copyCarrier N) := by
  intro y hy
  rcases himage ⟨y, hy, rfl⟩ with hOld | hNew
  · rcases hOld with ⟨x, hx, hxy⟩
    exact hxy ▸ hcopy hx
  · exact hNew.1

end RauzyN4.AnnularDoubleOpenCopy
