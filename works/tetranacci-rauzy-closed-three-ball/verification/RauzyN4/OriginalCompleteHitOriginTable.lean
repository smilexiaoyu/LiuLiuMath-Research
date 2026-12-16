import RauzyN4.OriginalCompleteHitNormalizedStep

/-! Kernel-checked unique coarse origins of complete child cells. Together
with full-parent recovery this makes actual hit multiplicity nondecreasing.
It does not assert that punctured homology stabilizes. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common.Cofaces.ExactStrata.Renormalization
open Faces Faces.Finite
set_option autoImplicit false
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000

def separatedOrigins (L : Cells) : Prop :=
  ∀ c ∈ L, ∀ d ∈ L, ∀ j k : Fin 5, child c j = child d k → c = d
instance (L : Cells) : Decidable (separatedOrigins L) := by
  unfold separatedOrigins
  infer_instance

theorem table_separated_origins : ∀ i : Fin 1220,
    separatedOrigins (Table.row i).members := by decide +kernel

theorem table_member_card_bound : ∀ i : Fin 1220,
    (Table.row i).members.toFinset.card ≤ 6 := by decide +kernel

end RauzyN4.Coloured.Common.Cofaces.ExactStrata.Renormalization
