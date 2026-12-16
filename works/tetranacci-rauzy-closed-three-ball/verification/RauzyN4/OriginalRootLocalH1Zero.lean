import RauzyN4.OriginalRootNoCutPoints
import RauzyN4.OriginalRootLocalLowDegrees
import RauzyN4.ConnectedReducedIntegerHomology

/-! Unconditional actual punctured paths and local H1=0 for all original
root points. This is not the degree-two profile, disk, sphere or ball theorem. -/
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
namespace RauzyN4.OriginalIntegralHomology
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem puncturedRoot_image (r : Fin 12) (x : rootContact r) :
    Subtype.val '' puncturedRoot r x = rootContact r \ {(x : R4)} := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z.property,fun h => hz (Subtype.ext h)⟩
  · rintro ⟨hy,hne⟩
    exact ⟨⟨y,hy⟩,fun h => hne (congrArg Subtype.val h),rfl⟩

theorem original_punctured_root_connected (r : Fin 12) (x : rootContact r) :
    _root_.IsConnected (puncturedRoot r x) := by
  refine ⟨original_punctured_root_nonempty r x, ?_⟩
  apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
  rw [puncturedRoot_image]
  exact (Noncut.original_roots_no_cut_points r x).isPreconnected

theorem original_punctured_root_pathConnected (r : Fin 12) (x : rootContact r) :
    IsPathConnected (puncturedRoot r x) := by
  letI := rootContact_locallyPathConnectedSpace r
  have hopen : IsOpen (puncturedRoot r x) := isClosed_singleton.isOpen_compl
  exact hopen.isConnected_iff_isPathConnected.mp (original_punctured_root_connected r x)

theorem original_punctured_root_pathConnectedSpace (r : Fin 12) (x : rootContact r) :
    PathConnectedSpace (puncturedRoot r x) :=
  isPathConnected_iff_pathConnectedSpace.mp (original_punctured_root_pathConnected r x)

/-- The complete parameter of the actual path avoids the deleted root point. -/
theorem original_root_punctured_paths (r : Fin 12) (x y z : rootContact r)
    (hy : y ≠ x) (hz : z ≠ x) : ∃ q : Path y z, ∀ t, q t ≠ x :=
  (original_punctured_root_pathConnected r x).joinedIn y hy z hz

/-- Every point type of every original root now has zero local H1. -/
theorem original_local_H1_zero (r : Fin 12) (x : rootContact r) :
    IsZero (rootLocalHomology r x 1) := by
  letI := original_punctured_root_pathConnectedSpace r x
  exact (IntegerHomology.reducedZero_isZero_of_pathConnected
    (TopCat.of (puncturedRoot r x))).of_iso (original_local_H1_iso_reduced_puncture r x)

def original_puncture_H0_integer (r : Fin 12) (x : rootContact r) :
    puncturedRootHomology r x 0 ≅ IntegerHomology.coefficients := by
  letI := original_punctured_root_pathConnectedSpace r x
  haveI := IntegerHomology.pointAugmentation_isIso_of_pathConnected (TopCat.of (puncturedRoot r x))
  exact asIso (IntegerHomology.pointAugmentation (TopCat.of (puncturedRoot r x)))

end RauzyN4.OriginalIntegralHomology
