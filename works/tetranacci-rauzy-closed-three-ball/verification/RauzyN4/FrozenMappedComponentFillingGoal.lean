import RauzyN4.FrozenComponentIntegerFillingGoal
import DifferentialGeometry.Topology.PiecewiseLinear.FirstHomologyCarrying

noncomputable section
open Set Topology Classical CategoryTheory
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.MappedComponentFillingGoal
open ComponentIntegerFillingGoal
set_option autoImplicit false
set_option Elab.async false

/-- Vanishing of the actual INTEGER H1 map is the only homological input.
The output is a literal chain in the actual target component, not merely a
zero class, and it retains the whole original loop parametrization. -/
def MappedComponentFillingGoal : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y)),
    integralSingularHomologyMap 1 f = 0 → ∀ (x : X) (p : Path x x),
    ∃ d : (integralSingularChains (pathComponent (f x))).X 2,
      (integralSingularChains (pathComponent (f x))).d 2 1 d =
        integralPathChain (componentLoop (p.map f.continuous)) ∧
      ∃ K : Set Y, IsCompact K ∧ K ⊆ pathComponent (f x) ∧
        ((integralSingularChainMap (singularSubspaceInclusion (pathComponent (f x)))).f 2 d) ∈
          integralSingularChainsIn 2 K

end RauzyN4.MappedComponentFillingGoal
