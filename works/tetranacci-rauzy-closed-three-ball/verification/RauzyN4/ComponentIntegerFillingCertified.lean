import RauzyN4.IntegerComponentProjection
import RauzyN4.FrozenMappedComponentFillingGoal

noncomputable section
open Set Topology Classical CategoryTheory
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.ComponentIntegerFillingCertified
open ComponentIntegerFillingGoal IntegerComponentProjection
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {X : Type} [TopologicalSpace X]

def restrictedProject (n : ℕ) (P : Set X) (c : (integralSingularChains X).X n) :
    (integralSingularChains P).X n :=
  integralSingularChainRestriction n P ⟨project n P c, project_mem n P c⟩

theorem inclusion_restrictedProject (n : ℕ) (P : Set X) (c : (integralSingularChains X).X n) :
    (integralSingularChainMap (singularSubspaceInclusion P)).f n (restrictedProject n P c) =
      project n P c := integralSingularChainRestriction_inclusion n P _

theorem componentLoop_map {x : X} (p : Path x x) :
    (componentLoop p).map (singularSubspaceInclusion (pathComponent x)).continuous = p := by
  ext t
  rfl

theorem loop_carried {x : X} (p : Path x x) :
    integralPathChain p ∈ integralSingularChainsIn 1 (pathComponent x) := by
  rw [integralSingularChainsIn_eq_range]
  refine ⟨integralPathChain (componentLoop p), ?_⟩
  rw [integralPathChain_map, componentLoop_map]

/-- The output differential is the EXACT original path chain with only its
codomain restricted. The original coefficients, signs and parameters survive. -/
theorem boundary_restrictedProject {x : X} (p : Path x x)
    (c : (integralSingularChains X).X 2)
    (hc : (integralSingularChains X).d 2 1 c = integralPathChain p) :
    (integralSingularChains (pathComponent x)).d 2 1 (restrictedProject 2 (pathComponent x) c) =
      integralPathChain (componentLoop p) := by
  apply integralSingularChainInclusion_injective 1 (pathComponent x)
  rw [integralSingularChainMap_boundary, inclusion_restrictedProject,
    ← project_boundary 1 (pathComponent x) (pathComponent_saturated x), hc,
    project_eq_self 1 (pathComponent x) (loop_carried p),
    integralPathChain_map, componentLoop_map]

theorem original_component_goal : ComponentBoundaryGoal := by
  intro X _ x p c hc
  refine ⟨restrictedProject 2 (pathComponent x) c, boundary_restrictedProject p c hc, ?_, ?_⟩
  · intro σ
    rw [inclusion_restrictedProject]
    exact project_coefficient 2 (pathComponent x) c σ
  · rw [inclusion_restrictedProject]
    exact exists_isCompact_subset_integralSingularChainsIn 2 (pathComponent x)
      (project_mem 2 (pathComponent x) c)

/-- Projection cannot enlarge ANY pre-existing carrier, including a prescribed
open ball or the union of precisely the original nonzero simplex images. -/
theorem filling_keeps_carrier (P B : Set X) (c : (integralSingularChains X).X 2)
    (hc : c ∈ integralSingularChainsIn 2 B) :
    (integralSingularChainMap (singularSubspaceInclusion P)).f 2 (restrictedProject 2 P c) ∈
      integralSingularChainsIn 2 B := by
  rw [inclusion_restrictedProject]
  exact project_preserves_carrier 2 P B hc

theorem integer_boundary_of_class_zero {x : X} (p : Path x x)
    (hp : integralLoopHomologyClass p = 0) :
    ∃ c : (integralSingularChains X).X 2,
      (integralSingularChains X).d 2 1 c = integralPathChain p := by
  have hz : integralSingularCycleClass 0 X (integralLoopCycle p) = 0 := hp
  obtain ⟨c,hc⟩ := (integralSingularCycleClass_eq_zero_iff 0 X (integralLoopCycle p)).mp hz
  exact ⟨c, congrArg Subtype.val hc⟩

theorem component_filling_of_class_zero {x : X} (p : Path x x)
    (hp : integralLoopHomologyClass p = 0) :
    ∃ d : (integralSingularChains (pathComponent x)).X 2,
      (integralSingularChains (pathComponent x)).d 2 1 d = integralPathChain (componentLoop p) ∧
      ∃ K : Set X, IsCompact K ∧ K ⊆ pathComponent x ∧
        (integralSingularChainMap (singularSubspaceInclusion (pathComponent x))).f 2 d ∈
          integralSingularChainsIn 2 K := by
  obtain ⟨c,hc⟩ := integer_boundary_of_class_zero p hp
  obtain ⟨d,hd,_,hK⟩ := original_component_goal X x p c hc
  exact ⟨d,hd,hK⟩

theorem original_mapped_goal : MappedComponentFillingGoal.MappedComponentFillingGoal := by
  intro X Y _ _ f hf x p
  apply component_filling_of_class_zero (p.map f.continuous)
  rw [← integralLoopHomologyClass_map, hf]
  rfl

end RauzyN4.ComponentIntegerFillingCertified
