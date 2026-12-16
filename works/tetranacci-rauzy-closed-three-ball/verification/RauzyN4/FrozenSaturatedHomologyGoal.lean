import RauzyN4.IntegralComplementRestriction

noncomputable section
open Set Topology
open DifferentialGeometry.Topology
namespace RauzyN4.SaturatedHomologyGoal
set_option autoImplicit false
set_option Elab.async false

/-- A union of whole path components injects on actual integral homology
in every positive degree, even if the union is not open or is empty. -/
def SaturatedInclusionGoal : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (P : Set X),
    IntegerComponentProjection.PathSaturated P → ∀ n : ℕ,
      Function.Injective (integralSingularHomologyMap (n+1) (singularSubspaceInclusion P))

end RauzyN4.SaturatedHomologyGoal
