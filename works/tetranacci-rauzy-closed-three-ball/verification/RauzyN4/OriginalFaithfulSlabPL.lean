import RauzyN4.OriginalFaithfulSlabGeometry
import RauzyN4.FiniteFrontierPLManifold
import RauzyN4.CleanCorePartitionProvider
import DifferentialGeometry.Topology.PiecewiseLinear.PolygonalSchoenflies

/-!
Finite PL triangulation of the literal compact slab between the SAME two
produced faithful tails.  Its whole boundary consists of the same two
new surfaces, with an explicit two-element component correspondence.
-/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalFaithfulEndSystem
open SphericalCoreDomains FiniteCapDecomposition OriginalPLSurfaceCore
open OriginalSurfaceCoreExhaustion OriginalComplementComponents
open OriginalIncompressibleEndSurfaces OriginalFaithfulTailCollar

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
local instance : DecidableEq R3Coordinates := Classical.decEq _

variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}
  {hp : p ∉ O}

def System.slabBoundaryComplex (d : System O hO p hp) (j k : ℕ) (i : Index O) :
    Bool → Geometry.SimplicialComplex ℝ R3Coordinates
  | false => connectedComponentComplex (boundaryComplex 3 (d.core j i).state.core.complex)
      (d.newIndex j i)
  | true => connectedComponentComplex (boundaryComplex 3 (d.core k i).state.core.complex)
      (d.newIndex k i)

theorem System.slabBoundaryComplex_finite (d : System O hO p hp)
    (j k : ℕ) (i : Index O) (a : Bool) :
    (d.slabBoundaryComplex j k i a).faces.Finite := by
  cases a
  · letI : Finite (boundaryComplex 3 (d.core j i).state.core.complex).faces :=
      (boundaryComplex_faces_finite 3 (d.core j i).state.core.complex).to_subtype
    exact connectedComponentComplex_faces_finite _ _
  · letI : Finite (boundaryComplex 3 (d.core k i).state.core.complex).faces :=
      (boundaryComplex_faces_finite 3 (d.core k i).state.core.complex).to_subtype
    exact connectedComponentComplex_faces_finite _ _

theorem System.slabBoundaryComplex_manifold (d : System O hO p hp)
    (j k : ℕ) (i : Index O) (a : Bool) :
    IsCombinatorialManifold 2 (d.slabBoundaryComplex j k i a) := by
  cases a
  · exact (isCombinatorialManifold_boundaryComplex (d.core j i).state.core.complex
      (d.core j i).state.core.manifold).connectedComponentComplex (d.newIndex j i)
  · exact (isCombinatorialManifold_boundaryComplex (d.core k i).state.core.complex
      (d.core k i).state.core.manifold).connectedComponentComplex (d.newIndex k i)

theorem System.slabBoundaryComplex_connected (d : System O hO p hp)
    (j k : ℕ) (i : Index O) (a : Bool) :
    IsConnected (d.slabBoundaryComplex j k i a).space := by
  cases a
  · exact isConnected_connectedComponentComplex_space _ _
  · exact isConnected_connectedComponentComplex_space _ _

theorem System.slabBoundaryComplex_pairwise_disjoint (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O) :
    Pairwise (fun a b : Bool => Disjoint (d.slabBoundaryComplex j k i a).space
      (d.slabBoundaryComplex j k i b).space) := by
  have hd : Disjoint (boundary (d.core j i) (d.newIndex j i))
      (boundary (d.core k i) (d.newIndex k i)) :=
    (Set.disjoint_image_iff (coordinateChart_open p).injective).mp
      (d.new_surfaces_pairwise_disjoint i (ne_of_lt hjk))
  intro a b hab
  cases a <;> cases b
  · exact (hab rfl).elim
  · exact hd
  · exact hd.symm
  · exact (hab rfl).elim

theorem System.slabBoundaryComplex_union (d : System O hO p hp)
    (j k : ℕ) (i : Index O) :
    (⋃ a : Bool, (d.slabBoundaryComplex j k i a).space) =
      boundary (d.core j i) (d.newIndex j i) ∪ boundary (d.core k i) (d.newIndex k i) := by
  ext x
  constructor
  · intro hx
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
    cases a
    · exact Or.inl ha
    · exact Or.inr ha
  · rintro (hx | hx)
    · exact Set.mem_iUnion.mpr ⟨false, hx⟩
    · exact Set.mem_iUnion.mpr ⟨true, hx⟩

theorem System.slab_coordinate_isPolyhedron (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O) :
    IsPolyhedron (d.slabCoordinates j k i) := by
  let L := d.slabBoundaryComplex j k i
  letI : ∀ a : Bool, Finite (L a).faces :=
    fun a => (d.slabBoundaryComplex_finite j k i a).to_subtype
  have hfr : IsPolyhedron (frontier (d.slabCoordinates j k i)) := by
    rw [d.slab_coordinate_frontier hjk i]
    exact (isPolyhedron_space (L false)).union (isPolyhedron_space (L true))
  have hreg := d.slab_coordinate_regular hjk i
  have he : frontier (interior (d.slabCoordinates j k i)) =
      frontier (d.slabCoordinates j k i) := by
    rw [frontier, hreg, interior_interior, frontier,
      (d.slab_coordinate_compact j k i).isClosed.closure_eq]
  have h := isPolyhedron_closure_of_isPolyhedron_frontier isOpen_interior
    ((d.slab_coordinate_compact j k i).isBounded.subset interior_subset) (he.symm ▸ hfr)
  exact hreg ▸ h

structure SlabTriangulation (d : System O hO p hp) (j k : ℕ) (i : Index O) where
  complex : Geometry.SimplicialComplex ℝ R3Coordinates
  finite_faces : complex.faces.Finite
  manifold : IsCombinatorialManifoldWithBoundary 3 complex
  space_eq : complex.space = d.slabCoordinates j k i
  connected : IsConnected complex.space
  boundaryEquiv : Bool ≃ ConnectedComponents (boundaryComplex 3 complex).space
  boundary_eq : ∀ a : Bool,
    (connectedComponentComplex (boundaryComplex 3 complex) (boundaryEquiv a)).space =
      (d.slabBoundaryComplex j k i a).space

instance SlabTriangulation.finite {d : System O hO p hp} {j k : ℕ} {i : Index O}
    (N : SlabTriangulation d j k i) : Finite N.complex.faces := N.finite_faces.to_subtype

/-- A genuine finite PL 3-manifold is produced with the literal slab
carrier, not a replacement homotopy model. Both boundary components are
identified with the same two chosen surfaces. -/
theorem System.exists_slabTriangulation (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O) : Nonempty (SlabTriangulation d j k i) := by
  let L := d.slabBoundaryComplex j k i
  letI : ∀ a : Bool, Finite (L a).faces :=
    fun a => (d.slabBoundaryComplex_finite j k i a).to_subtype
  obtain ⟨R, hRf, hR⟩ := (d.slab_coordinate_isPolyhedron hjk i).exists_simplicialComplex
  letI : Finite R.faces := hRf.to_subtype
  have hreg : closure (interior R.space) = R.space := by
    rw [hR]
    exact d.slab_coordinate_regular hjk i
  have hfront : frontier R.space = ⋃ a : Bool, (L a).space := by
    rw [hR, d.slab_coordinate_frontier hjk i]
    exact (d.slabBoundaryComplex_union j k i).symm
  have hm : IsCombinatorialManifoldWithBoundary 3 R :=
    FiniteFrontierPLManifold.manifold_of_finite_frontiers R L
      (d.slabBoundaryComplex_manifold j k i) (by simp [R3Coordinates]) hreg hfront
      (d.slabBoundaryComplex_pairwise_disjoint hjk i)
  have hc : IsConnected R.space := by
    rw [hR]
    exact d.slab_coordinate_connected hjk i
  letI : Finite (boundaryComplex 3 R).faces := (boundaryComplex_faces_finite 3 R).to_subtype
  have hB : (boundaryComplex 3 R).space = ⋃ a : Bool, (L a).space := by
    rw [← frontier_space_eq_boundaryComplex_space_of_finrank
      (by simp [R3Coordinates]) R hm, hfront]
  obtain ⟨e, he⟩ := CleanCorePartitionProvider.exists_equiv_connectedComponents_of_finite_partition
    (boundaryComplex 3 R) (fun a : Bool => (L a).space)
    (d.slabBoundaryComplex_connected j k i) (fun a => (isPolyhedron_space (L a)).isClosed)
    (d.slabBoundaryComplex_pairwise_disjoint hjk i) hB
  exact ⟨{
    complex := R
    finite_faces := hRf
    manifold := hm
    space_eq := hR
    connected := hc
    boundaryEquiv := e
    boundary_eq := he
  }⟩

theorem SlabTriangulation.original_image {d : System O hO p hp}
    {j k : ℕ} {i : Index O} (N : SlabTriangulation d j k i) :
    coordinateChart p '' N.complex.space = d.slab j k i := by
  rw [N.space_eq, d.slab_coordinate_image j k i]

theorem System.slab_pathConnected (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O) : IsPathConnected (d.slab j k i) := by
  obtain ⟨N⟩ := d.exists_slabTriangulation hjk i
  rw [← N.original_image]
  exact (SimplicialComplex.isPathConnected_geometricSpace N.complex N.connected).image
    (coordinateChart_open p).continuous

theorem System.slabWithin_pathConnected (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O) : IsPathConnected (d.slabWithin j k i) := by
  have h := (d.slab_pathConnected hjk i).preimage_coe (d.slab_inside j k i)
  simpa only [slab, preimage_image_eq _ Subtype.val_injective] using h

end RauzyN4.OriginalFaithfulEndSystem
