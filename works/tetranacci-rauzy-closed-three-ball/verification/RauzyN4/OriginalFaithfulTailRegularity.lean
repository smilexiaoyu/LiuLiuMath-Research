import RauzyN4.OriginalFaithfulEndBoundaries

/-!
Regularity of the literal tails inside the original domain.  The same
actual core is regular closed, and the already identified tail frontier
lies in that core.  Hence taking the closed tail and then its interior
recovers exactly the original open tail.  No new core, surface or collar
is chosen here.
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
set_option maxHeartbeats 1600000
local instance : LocallyPathConnectedSpace SphereThree :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
local instance : DecidableEq R3Coordinates := Classical.decEq _

variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}
  {hp : p ∉ O}

def System.openTailWithin (d : System O hO p hp) (j : ℕ) (i : Index O) : Set O :=
  (Subtype.val : O → SphereThree) ⁻¹' d.tail j i

def System.closedTailWithin (d : System O hO p hp) (j : ℕ) (i : Index O) : Set O :=
  closure (d.openTailWithin j i)

def System.boundaryWithin (d : System O hO p hp) (j : ℕ) (i : Index O) : Set O :=
  (Subtype.val : O → SphereThree) ⁻¹' d.newSurface j i

theorem System.original_subset_domain (d : System O hO p hp) (j : ℕ) (i : Index O) :
    d.original j i ⊆ O :=
  fun _ hx => (branchSubsetExterior _ i ((d.core j i).originalInside hx)).1

theorem System.original_regularClosed (d : System O hO p hp) (j : ℕ) (i : Index O) :
    closure (interior (d.original j i)) = d.original j i := by
  refine (d.original_compact j i).isClosed.closure_interior_subset.antisymm ?_
  rintro y ⟨x, hx, rfl⟩
  have hxcl : x ∈ closure (interior (d.core j i).state.core.carrier) :=
    (core_regularClosed (d.core j i)).symm.subset hx
  have himg : coordinateChart p x ∈ closure
      (coordinateChart p '' interior (d.core j i).state.core.carrier) :=
    image_closure_subset_closure_image (coordinateChart_open p).continuous ⟨x, hxcl, rfl⟩
  exact closure_mono
    ((coordinateChart_open p).isOpenMap.image_interior_subset
      (d.core j i).state.core.carrier) himg

theorem System.originalWithin_regularClosed (d : System O hO p hp)
    (j : ℕ) (i : Index O) :
    closure (interior ((Subtype.val : O → SphereThree) ⁻¹' d.original j i)) =
      (Subtype.val : O → SphereThree) ⁻¹' d.original j i :=
  RelativeRegularClosedCover.subtype_regularClosed (d.original_subset_domain j i)
    (d.original_regularClosed j i)

theorem System.frontier_openTailWithin (d : System O hO p hp) (j : ℕ) (i : Index O) :
    frontier (d.openTailWithin j i) = d.boundaryWithin j i := by
  have himg : (Subtype.val : O → SphereThree) '' frontier (d.openTailWithin j i) =
      d.newSurface j i :=
    original_tail_frontier (d.core j i) (d.newIndex j i) (d.new_disjoint_root j i)
  apply Set.Subset.antisymm
  · intro x hx
    change x.val ∈ d.newSurface j i
    exact himg.subset ⟨x, hx, rfl⟩
  · intro x hx
    obtain ⟨y, hy, hyx⟩ := himg.symm.subset hx
    have he : y = x := Subtype.ext hyx
    exact he ▸ hy

theorem System.openTailWithin_open (d : System O hO p hp) (j : ℕ) (i : Index O) :
    IsOpen (d.openTailWithin j i) := by
  apply subset_interior_iff_isOpen.mp
  intro x hx
  by_contra hnot
  have hfr : x ∈ frontier (d.openTailWithin j i) := ⟨subset_closure hx, hnot⟩
  have hB : x.val ∈ d.newSurface j i := (d.frontier_openTailWithin j i).subset hfr
  exact hx.2 (d.new_surface_subset_original j i hB)

/-- The regular closed actual core prevents any point of the new
boundary from becoming interior after closure of its complementary tail. -/
theorem System.interior_closedTailWithin (d : System O hO p hp) (j : ℕ) (i : Index O) :
    interior (d.closedTailWithin j i) = d.openTailWithin j i := by
  let P : Set O := (Subtype.val : O → SphereThree) ⁻¹' d.original j i
  have hP : closure (interior P) = P := d.originalWithin_regularClosed j i
  have hUP : d.openTailWithin j i ⊆ Pᶜ := fun _ hx => hx.2
  have havoid : interior (d.closedTailWithin j i) ⊆ Pᶜ := by
    change interior (closure (d.openTailWithin j i)) ⊆ Pᶜ
    have h := interior_mono (closure_mono hUP)
    simpa only [closure_compl, interior_compl, hP] using h
  apply Set.Subset.antisymm
  · intro x hx
    by_contra hnot
    have hfr : x ∈ frontier (d.openTailWithin j i) :=
      ⟨interior_subset hx, fun hi => hnot (interior_subset hi)⟩
    have hB : x.val ∈ d.newSurface j i := (d.frontier_openTailWithin j i).subset hfr
    exact havoid hx (d.new_surface_subset_original j i hB)
  · exact interior_maximal subset_closure (d.openTailWithin_open j i)

theorem System.frontier_closedTailWithin (d : System O hO p hp) (j : ℕ) (i : Index O) :
    frontier (d.closedTailWithin j i) = d.boundaryWithin j i := by
  calc
    frontier (d.closedTailWithin j i) = d.closedTailWithin j i \ d.openTailWithin j i := by
      rw [frontier, (show IsClosed (d.closedTailWithin j i) from isClosed_closure).closure_eq,
        d.interior_closedTailWithin j i]
    _ = frontier (d.openTailWithin j i) := by
      change closure (d.openTailWithin j i) \ d.openTailWithin j i =
        frontier (d.openTailWithin j i)
      rw [frontier, (d.openTailWithin_open j i).interior_eq]
    _ = d.boundaryWithin j i := d.frontier_openTailWithin j i

theorem System.boundaryWithin_image (d : System O hO p hp) (j : ℕ) (i : Index O) :
    (Subtype.val : O → SphereThree) '' d.boundaryWithin j i = d.newSurface j i := by
  have hBO : d.newSurface j i ⊆ O :=
    (d.new_surface_subset_original j i).trans (d.original_subset_domain j i)
  rw [boundaryWithin, Subtype.image_preimage_coe, inter_eq_right.mpr hBO]

theorem System.closedTailWithin_image (d : System O hO p hp) (j : ℕ) (i : Index O) :
    (Subtype.val : O → SphereThree) '' d.closedTailWithin j i = d.closedTail j i := rfl

theorem System.openTailWithin_pathConnected (d : System O hO p hp)
    (j : ℕ) (i : Index O) : IsPathConnected (d.openTailWithin j i) := by
  have hTO : d.tail j i ⊆ O :=
    fun _ hx => (branchSubsetExterior _ i hx.1).1
  exact (d.tail_pathConnected j i).preimage_coe hTO

theorem System.closedTailWithin_connected (d : System O hO p hp)
    (j : ℕ) (i : Index O) : IsConnected (d.closedTailWithin j i) :=
  (d.openTailWithin_pathConnected j i).isConnected.closure

theorem System.boundaryWithin_pathConnected (d : System O hO p hp)
    (j : ℕ) (i : Index O) : IsPathConnected (d.boundaryWithin j i) := by
  have hB : IsPathConnected (d.newSurface j i) :=
    (boundary_pathConnected (d.core j i) (d.newIndex j i)).image
      (coordinateChart_open p).continuous
  exact hB.preimage_coe
    ((d.new_surface_subset_original j i).trans (d.original_subset_domain j i))

theorem System.boundaryWithin_connected (d : System O hO p hp)
    (j : ℕ) (i : Index O) : IsConnected (d.boundaryWithin j i) :=
  (d.boundaryWithin_pathConnected j i).isConnected

theorem System.boundaryWithin_nonempty (d : System O hO p hp)
    (j : ℕ) (i : Index O) : (d.boundaryWithin j i).Nonempty :=
  (d.boundaryWithin_pathConnected j i).nonempty

end RauzyN4.OriginalFaithfulEndSystem
