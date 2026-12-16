import RauzyN4.OriginalHighHitPeriodData

/-! The balanced lookup definitions are exactly the displayed finite arrays.
This is kernel-proved extensional equality, not a change in table data. -/
noncomputable section
namespace RauzyN4.PunctureGeometry.CompleteHitTower.HighHitDynamics
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem successorMask_storage_binding :
    successorMaskValues.toList = (List.finRange 1220).map successorMask := by decide +kernel

theorem nextIndex_storage_binding :
    nextIndexValues.toList = (List.finRange 1220).map nextIndex := by decide +kernel

theorem secondIndex_storage_binding :
    secondIndexValues.toList = (List.finRange 1220).map secondIndex := by decide +kernel

theorem fourthIndex_storage_binding :
    fourthIndexValues.toList = (List.finRange 1220).map fourthIndex := by decide +kernel

end RauzyN4.PunctureGeometry.CompleteHitTower.HighHitDynamics
