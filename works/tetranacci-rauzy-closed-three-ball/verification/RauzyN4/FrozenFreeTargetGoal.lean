import RauzyN4.FrozenEndImageFillingGoal
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

/-! No bound on rank or finite generation is allowed in the target class. -/
noncomputable section
namespace RauzyN4.FreeTargetGoal
open EndImageFillingGoal
set_option autoImplicit false
set_option Elab.async false

def FrozenFreeTargetGoal : Prop :=
  ∀ (G : Type) [Group G] [IsFreeGroup G], NoPerfectSubgroups G

end RauzyN4.FreeTargetGoal
