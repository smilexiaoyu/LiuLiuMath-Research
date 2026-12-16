import RauzyN4.OriginalRootANRFinal
import Mathlib.Topology.Homotopy.Contractible

/-! A contraction in each unchanged original root, fixing any prescribed
root point. It uses the ALREADY PROVED original absolute extension, not
contractibility inferred from the ANR property alone. -/
noncomputable section
open Set Topology
open scoped unitInterval
namespace RauzyN4.OriginalExtensor
set_option maxHeartbeats 3000000

def rootGlobalRetraction (r : Fin 12) : C(ANR.StableCoordinates, rootContact r) :=
  Classical.choose (original_root_three_space_retraction r)

@[simp] theorem rootGlobalRetraction_coordinates (r : Fin 12) (x : rootContact r) :
    rootGlobalRetraction r (ANR.rootCoordinates r x) = x :=
  Classical.choose_spec (original_root_three_space_retraction r) x

/-- This is an actual original-valued homotopy, not a nerve homotopy. -/
def rootStrongContraction (r : Fin 12) (p : rootContact r) :
    (ContinuousMap.id (rootContact r)).Homotopy (ContinuousMap.const _ p) where
  toFun tx := rootGlobalRetraction r
    ((1 - (tx.1 : ℝ)) • ANR.rootCoordinates r tx.2 +
      (tx.1 : ℝ) • ANR.rootCoordinates r p)
  continuous_toFun := by fun_prop
  map_zero_left x := by simp
  map_one_left x := by simp

@[simp] theorem rootStrongContraction_fixed (r : Fin 12) (p : rootContact r) (t : I) :
    rootStrongContraction r p (t,p) = p := by
  change rootGlobalRetraction r
    ((1 - (t : ℝ)) • ANR.rootCoordinates r p + (t : ℝ) • ANR.rootCoordinates r p) = p
  rw [← add_smul, sub_add_cancel, one_smul, rootGlobalRetraction_coordinates]

/-- No contractibility input: all twelve original compact roots are included. -/
theorem original_roots_contractible (r : Fin 12) : ContractibleSpace (rootContact r) := by
  obtain ⟨p,hp⟩ := (rootContact_isPathConnected r).nonempty
  exact (contractible_iff_id_nullhomotopic (rootContact r)).mpr
    ⟨⟨p,hp⟩,⟨rootStrongContraction r ⟨p,hp⟩⟩⟩

end RauzyN4.OriginalExtensor
