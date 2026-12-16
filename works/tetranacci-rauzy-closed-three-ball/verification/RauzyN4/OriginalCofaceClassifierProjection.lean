import RauzyN4.OriginalRootHighHitPointedModels
/-! Project the verified classifier data through dependent transports without reducing their large equality proofs. This is a proved projection identity, not a change of classifier or kernel mode. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common.Cofaces.Faces.Finite
set_option maxHeartbeats 1000000
theorem transport_good {A B : Row} (h : A = B) (C : Classifier B.expanded) :
    ((congrArg (fun Q : Row => Classifier Q.expanded) h).mpr C).good = C.good := by
  cases h
  rfl
theorem allClassifiers_good_eq_packaged (i : Fin 1220) :
    (allClassifiers i).good = (packaged i).2.good := by
  have h : Table.row i = (packaged i).1.value := by
    simpa only [packaged_index] using (packaged i).1.binding
  change ((congrArg (fun Q : Row => Classifier Q.expanded) h).mpr (packaged i).2).good = _
  exact transport_good h (packaged i).2
end RauzyN4.Coloured.Common.Cofaces.Faces.Finite
