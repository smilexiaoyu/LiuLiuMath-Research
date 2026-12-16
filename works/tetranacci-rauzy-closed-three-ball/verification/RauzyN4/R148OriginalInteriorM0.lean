import RauzyN4.R148NormalizedRowCertificate
import RauzyN4.R148GoodLookupDataCertificate

/-! The finite certificates are instantiated here on the unchanged original
four-bonacci tile.  Neither local homology nor a ball homeomorphism is an
input or a conclusion of this stage. -/
noncomputable section
namespace RauzyN4.R148OriginalInteriorM0
set_option autoImplicit false

/-- All original interior points sufficiently close to any original tile
point merge within each prescribed target ball. -/
theorem original_interior_M0 : OriginalStopping.originalInteriorM0 := by
  exact R148ContextFiniteStarMerging.originalInteriorM0_of_normalized_rows
    R148GoodLookupData.goodLookup
    R148GoodLookupDataCertificate.goodLookupCertificate
    R148NormalizedRowCertificate.all_normalized_row_certificates

end RauzyN4.R148OriginalInteriorM0
