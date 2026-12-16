import RauzyN4.FrozenSameKernelCommutatorGoal

/-! Independently stated small-source factorization into the same original
local kernel.  The radius precedes the source space, map, all source and
ambient basepoints, and the actual connecting path.  No nullhomotopy,
kernel membership, factorization, injectivity, or surjectivity is input.
-/

noncomputable section
open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology

namespace RauzyN4.OriginalSmallSourceKernelGoal
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal SameKernelCommutatorGoal

set_option autoImplicit false
set_option Elab.async false

def FrozenOriginalSmallSourceKernelGoal : Prop :=
  ∀ (inside : Bool) (O : Set Space3), IsOpen O →
  ∀ p : ↥(closedSide inside ∩ O),
  ∃ δ : ℝ, 0 < δ ∧
    ∀ (X : Type) [TopologicalSpace X]
      (h : C(X, ↥(openSide inside ∩ O))),
      (∀ x, dist (h x : Space3) (p : Space3) < δ) →
      ((localInclusion inside O).comp h).Nullhomotopic ∧
      ∀ (x : X) (a : ↥(openSide inside ∩ O)) (β : Path a (h x)),
        ∃ φ : FundamentalGroup X x →* localKernel inside O a,
          (localKernel inside O a).subtype.comp φ =
            (fundamentalGroupChangeBasepoint β).toMonoidHom.comp
              (FundamentalGroup.map h x) ∧
          (Function.Injective φ ↔ Function.Injective (FundamentalGroup.map h x))

end RauzyN4.OriginalSmallSourceKernelGoal
