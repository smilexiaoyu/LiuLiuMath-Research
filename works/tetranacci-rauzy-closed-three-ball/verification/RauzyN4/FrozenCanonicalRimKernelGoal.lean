import RauzyN4.CanonicalRimOverlap
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Frozen exact target: same disk, same raw gluing quotient, actual rim
subspace, complete boundary map, and original disk-center basepoint. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.CanonicalRimGoal
open CanonicalRim
set_option autoImplicit false
set_option Elab.async false

def FrozenOriginalRimKernel (R : Disk → Disk → Prop) (hR : BoundaryOnly R) : Prop :=
  let B := ↥(rim R hR)
  let b := rimCircleMap R hR (1:Circle)
  let m := FundamentalGroup.map (rimCircleMap R hR) (1:Circle)
    (fundamentalGroupCircleEquivInt.symm (Multiplicative.ofAdd (1:ℤ)))
  ∃ j : FundamentalGroup B b →* FundamentalGroup (Quot R)
    (Quot.mk R (⟨0,by simp⟩ : Complex.ClosedUnitDisc)),
    Function.Surjective j ∧ j.ker = Subgroup.normalClosure {m} ∧
    ∃ E : (FundamentalGroup B b ⧸ Subgroup.normalClosure {m}) ≃*
        FundamentalGroup (Quot R) (Quot.mk R (⟨0,by simp⟩ : Complex.ClosedUnitDisc)),
      ∀ g, E (QuotientGroup.mk g) = j g

end RauzyN4.CanonicalRimGoal
