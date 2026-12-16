import RauzyN4.R148OriginalInteriorM0
import RauzyN4.R148ActualExteriorNeighborhoodCover

/-! Two-sided local merging for the unchanged original tile.  The statements
quantify over points in the entire closed tile.  They do not assert puncture
homology, a boundary homeomorphism, or a closed-ball homeomorphism. -/
noncomputable section
namespace RauzyN4.R148TwoSidedM0
open OriginalStopping R148ActualExteriorNeighborhoodCover
set_option autoImplicit false

/-- The complete original tile satisfies both interior and exterior M0. -/
theorem original_two_sided_M0 :
    originalInteriorM0 ∧ originalExteriorM0 := by
  exact ⟨R148OriginalInteriorM0.original_interior_M0,
    originalExteriorM0_of_interiorM0 R148OriginalInteriorM0.original_interior_M0⟩

/-- Exterior M0 for every point of every actual A3 lattice tile. -/
theorem actual_lattice_exterior_M0 {central : Z4} (hc : IsA3 central)
    (x : stablePlane) (hx : x ∈ planeTranslate central) :
    R148ExteriorM0Gluing.exteriorM0At central x :=
  actual_exteriorM0_of_interiorM0
    R148OriginalInteriorM0.original_interior_M0 hc x hx

end RauzyN4.R148TwoSidedM0
