import RauzyN4.FrozenCompletionBoundarySurfaceGoal

/-! Explicit normal-coordinate deletion on the ACTUAL half-space boundary. -/
noncomputable section
open Set Topology
namespace RauzyN4.HalfSpaceBoundaryCoordinates
open CompletionBoundarySurfaceGoal CompletionBoundaryCharts
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

abbrev Half3 := EuclideanHalfSpace 3

def dropNormal (v : Half3) : Plane2 :=
  WithLp.toLp 2 (fun i : Fin 2 => v.val i.succ)

def insertNormal (v : Plane2) : Half3 :=
  ⟨WithLp.toLp 2 (Fin.cons 0 (fun i : Fin 2 => v i)), le_rfl⟩

@[simp] theorem insertNormal_zero (v : Plane2) : (insertNormal v).val 0 = 0 := rfl

@[simp] theorem drop_insert (v : Plane2) : dropNormal (insertNormal v) = v := by
  ext i
  rfl

theorem insert_drop (v : Half3) (hv : v.val 0 = 0) :
    insertNormal (dropNormal v) = v := by
  apply Subtype.ext
  ext i
  fin_cases i
  · exact hv.symm
  · rfl
  · rfl

theorem continuous_dropNormal : Continuous dropNormal := by
  unfold dropNormal
  fun_prop

theorem continuous_insertNormal : Continuous insertNormal := by
  unfold insertNormal
  fun_prop

theorem not_mem_interior (v : Plane2) : insertNormal v ∉ halfInterior := by
  change ¬ (0 : ℝ) < 0
  exact lt_irrefl _

def zeroSliceHomeomorph : ↥(halfInteriorᶜ : Set Half3) ≃ₜ Plane2 where
  toFun v := dropNormal v.val
  invFun v := ⟨insertNormal v,not_mem_interior v⟩
  left_inv v := by
    apply Subtype.ext
    apply insert_drop
    exact le_antisymm (le_of_not_gt v.property) v.val.property
  right_inv := drop_insert
  continuous_toFun := continuous_dropNormal.comp continuous_subtype_val
  continuous_invFun := continuous_insertNormal.subtype_mk _

end RauzyN4.HalfSpaceBoundaryCoordinates
