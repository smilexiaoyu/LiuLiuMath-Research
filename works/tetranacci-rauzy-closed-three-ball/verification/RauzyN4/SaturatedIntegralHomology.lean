import RauzyN4.FrozenSaturatedHomologyGoal
import DifferentialGeometry.Topology.Homology.CycleClassMaps

/-! Original chain projection proves injection for unions of path components.
There is no openness or nonemptiness hypothesis on the selected components. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.SaturatedIntegralHomology
open IntegerComponentProjection ComponentIntegerFillingCertified
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {X : Type} [TopologicalSpace X]

theorem inclusion_injective (P : Set X) (hP : PathSaturated P) (n : ℕ) :
    Function.Injective (integralSingularHomologyMap (n+1) (singularSubspaceInclusion P)) := by
  let i := singularSubspaceInclusion P
  have hz (z : integralSingularHomology (n+1) P)
      (h : integralSingularHomologyMap (n+1) i z = 0) : z = 0 := by
    obtain ⟨c,rfl⟩ := integralSingularCycleClass_surjective n P z
    rw [integralSingularCycleClass_map] at h
    obtain ⟨b,hb⟩ := (integralSingularCycleClass_eq_zero_iff n X
      (integralSingularCycleMap n i c)).mp h
    apply (integralSingularCycleClass_eq_zero_iff n P c).mpr
    refine ⟨restrictedProject (n+2) P b,?_⟩
    apply Subtype.ext
    apply integralSingularChainInclusion_injective (n+1) P
    change (integralSingularChainMap i).f (n+1)
      ((integralSingularChains P).d (n+2) (n+1) (restrictedProject (n+2) P b)) =
        (integralSingularChainMap i).f (n+1) c.val
    rw [integralSingularChainMap_boundary, inclusion_restrictedProject,
      ← project_boundary (n+1) P hP]
    have hbval : (integralSingularChains X).d (n+2) (n+1) b =
        (integralSingularChainMap i).f (n+1) c.val := congrArg Subtype.val hb
    rw [hbval]
    apply project_eq_self (n+1) P
    rw [integralSingularChainsIn_eq_range]
    exact ⟨c.val,rfl⟩
  intro a b hab
  apply sub_eq_zero.mp
  apply hz (a-b)
  rw [map_sub,hab,sub_self]

theorem original_frozen_goal : SaturatedHomologyGoal.SaturatedInclusionGoal :=
  fun _ _ P hP n => inclusion_injective P hP n

theorem clopen_saturated (P : Set X) (hP : IsClopen P) : PathSaturated P := by
  intro x y hx hxy
  obtain ⟨q⟩ := hxy
  have hr : range q ⊆ connectedComponent x :=
    (isConnected_range q.continuous).subset_connectedComponent ⟨0,q.source⟩
  exact hP.connectedComponent_subset hx (hr ⟨1,q.target⟩)

theorem clopen_inclusion_injective (P : Set X) (hP : IsClopen P) (n : ℕ) :
    Function.Injective (integralSingularHomologyMap (n+1) (singularSubspaceInclusion P)) :=
  inclusion_injective P (clopen_saturated P hP) n

theorem homeomorph_bijective {Y : Type} [TopologicalSpace Y] (e : X ≃ₜ Y) (n : ℕ) :
    Function.Bijective (integralSingularHomologyMap n (⟨e,e.continuous⟩ : C(X,Y))) := by
  let f : C(X,Y) := ⟨e,e.continuous⟩
  let g : C(Y,X) := ⟨e.symm,e.symm.continuous⟩
  have hgf : g.comp f = ContinuousMap.id X := by ext x; exact e.symm_apply_apply x
  have hfg : f.comp g = ContinuousMap.id Y := by ext y; exact e.apply_symm_apply y
  have hl : (integralSingularHomologyMap n g).comp (integralSingularHomologyMap n f) =
      LinearMap.id := by rw [← integralSingularHomologyMap_comp,hgf,integralSingularHomologyMap_id]
  have hr : (integralSingularHomologyMap n f).comp (integralSingularHomologyMap n g) =
      LinearMap.id := by rw [← integralSingularHomologyMap_comp,hfg,integralSingularHomologyMap_id]
  have hleft : Function.LeftInverse (integralSingularHomologyMap n g) (integralSingularHomologyMap n f) :=
    fun x => LinearMap.congr_fun hl x
  refine ⟨hleft.injective,?_⟩
  intro y
  exact ⟨integralSingularHomologyMap n g y, LinearMap.congr_fun hr y⟩

end RauzyN4.SaturatedIntegralHomology
