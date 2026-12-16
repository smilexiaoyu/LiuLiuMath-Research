import RauzyN4.SmallLoopKernelCertified
import DifferentialGeometry.Topology.Homology.ChainSupportCompact
import DifferentialGeometry.Topology.Homology.HurewiczOne

noncomputable section
open Set Topology Classical CategoryTheory
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.ComponentIntegerFillingGoal
set_option autoImplicit false
set_option Elab.async false

/-- The same original path, with only its codomain restricted. -/
def componentLoop {X : Type} [TopologicalSpace X] {x : X} (p : Path x x) :
    Path (⟨x, mem_pathComponent_self x⟩ : pathComponent x) ⟨x, mem_pathComponent_self x⟩ where
  toFun t := ⟨p t, ⟨(p.subpath 0 t).cast p.source.symm rfl⟩⟩
  continuous_toFun := p.continuous.subtype_mk _
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

/-- From ANY actual integer filling, produce a filling in the actual path
component, deleting only simplices outside it; preserve every surviving
coefficient and the literal original loop chain. No component openness is assumed. -/
def ComponentBoundaryGoal : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (x : X) (p : Path x x)
    (c : (integralSingularChains X).X 2),
    (integralSingularChains X).d 2 1 c = integralPathChain p →
    ∃ d : (integralSingularChains (pathComponent x)).X 2,
      (integralSingularChains (pathComponent x)).d 2 1 d = integralPathChain (componentLoop p) ∧
      (∀ σ : integralSingularSimplex 2 X,
        integralSingularChainRepr 2 X
          ((integralSingularChainMap (singularSubspaceInclusion (pathComponent x))).f 2 d) σ =
          if range (integralSingularSimplexEquiv 2 X σ) ⊆ pathComponent x then
            integralSingularChainRepr 2 X c σ else 0) ∧
      ∃ K : Set X, IsCompact K ∧ K ⊆ pathComponent x ∧
        ((integralSingularChainMap (singularSubspaceInclusion (pathComponent x))).f 2 d) ∈
          integralSingularChainsIn 2 K

end RauzyN4.ComponentIntegerFillingGoal
