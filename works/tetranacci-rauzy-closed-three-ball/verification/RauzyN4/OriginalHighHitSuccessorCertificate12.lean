import RauzyN4.OriginalHighHitSuccessorData
noncomputable section
open Set
namespace RauzyN4.PunctureGeometry.CompleteHitTower.HighHitDynamics
open Coloured.Common Coloured.Common.Cofaces Coloured.Common.Cofaces.Faces
open Coloured.Common.Cofaces.Faces.Finite
open Coloured.Common.Cofaces.ExactStrata.Renormalization
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
theorem block_certificate_12 : blockCheck 12 = true ∧
    blockCandidateCount 12 = 54 ∧ blockRejectedCount 12 = 0 := by
  simp only [blockCheck,stepCheckBool,maskFaithfulBool,blockCandidateCount,blockRejectedCount,
    parentCompleteGoods,allClassifiers_good_eq_packaged]
  decide +kernel
end RauzyN4.PunctureGeometry.CompleteHitTower.HighHitDynamics
