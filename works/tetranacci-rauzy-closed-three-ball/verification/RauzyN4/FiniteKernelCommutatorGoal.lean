import RauzyN4.OriginalOrdinarySourceCertified

/-! A literal finite-support target inside the SAME original local kernel.

The finite set of commutator witnesses is an output.  Neither finite
generation of the whole kernel nor perfection of a finite stage is an input
or a conclusion.  The commutator on the right is the commutator of the
finite generated subgroup, mapped by its actual subtype inclusion into κ.
-/

noncomputable section
open Set Topology

namespace RauzyN4.FiniteKernelCommutatorGoal
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal SameKernelCommutatorGoal

set_option autoImplicit false
set_option Elab.async false

/-- Every prescribed finite part of the original κ has one finite enlarged
support in whose internal commutator it lies.  The ambient, side and
basepoint are exactly those defining the original kernel. -/
def FrozenFiniteKernelCommutatorSupport : Prop :=
  ∀ (inside : Bool) (O : Set Space3), IsOpen O →
    ∀ (a : ↥(openSide inside ∩ O)) (S : Finset (localKernel inside O a)),
      ∃ T : Finset (localKernel inside O a), S ⊆ T ∧
        Subgroup.closure (↑S : Set (localKernel inside O a)) ≤
          (commutator (Subgroup.closure (↑T : Set (localKernel inside O a)))).map
            (Subgroup.closure (↑T : Set (localKernel inside O a))).subtype

end RauzyN4.FiniteKernelCommutatorGoal
