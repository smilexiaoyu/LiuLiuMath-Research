import RauzyN4.OriginalRootPunctureSmallCoverRealizationChains

/-! The constructed whole-stage transitions preserve ACTUAL singular H1.
This is proved from the explicit small-chain correction and barycentric
subdivision homotopy, not assumed as an interface field. -/
noncomputable section
open Set CategoryTheory AlgebraicTopology ContinuousMap Module
open DifferentialGeometry.Topology
namespace RauzyN4.PunctureGeometry
set_option autoImplicit false
set_option maxHeartbeats 10000000

namespace SmallCoverRealization
variable {r : Fin 12} {x : rootContact r}

def subdividedCycle (z : integralSingularCycles 0 (Puncture r x)) (k : ℕ) :
    integralSingularCycles 0 (Puncture r x) :=
  ⟨integralSingularSubdivisionIterate 1 k z.val, by
    change (integralSingularChains (Puncture r x)).d 1 0
      (integralSingularSubdivisionIterate 1 k z.val) = 0
    rw [integralSingularSubdivisionIterate_boundary, z.property, map_zero]⟩

theorem subdivision_preserves_class (z : integralSingularCycles 0 (Puncture r x)) (k : ℕ) :
    integralSingularCycleClass 0 (Puncture r x) (subdividedCycle z k) =
      integralSingularCycleClass 0 (Puncture r x) z := by
  apply integralSingularCycleClass_eq_of_sub_mem_range 0
  refine ⟨-integralSingularSubdivisionIterateHomotopy 1 k z.val, ?_⟩
  change (integralSingularChains (Puncture r x)).d 2 1
      (-integralSingularSubdivisionIterateHomotopy 1 k z.val) =
    integralSingularSubdivisionIterate 1 k z.val - z.val
  rw [map_neg, integralSingularSubdivisionIterateHomotopy_cycle 0 k z.val z.property]
  abel

end SmallCoverRealization

namespace UniformStage
variable {r : Fin 12} {x : rootContact r} {n floor : ℕ}
variable (D : StageData r x n floor) (k : ℕ) (hk : D.threshold ≤ k)

theorem transitionCycles_realization (z : HitRelationCycles r x n) :
    integralSingularCycleClass 0 (Puncture r x)
      (hitCycleMap r x (targetDepth D) (transitionCycles D k hk z)) =
      integralSingularCycleClass 0 (Puncture r x) (hitCycleMap r x n z) := by
  let zs := SmallCoverRealization.subdividedCycle (hitCycleMap r x n z) k
  have hz : zs.val ∈ integralSingularSmallChains 1 D.coverData.openSet :=
    subdividedR1_small D k hk z.val
  have h := SmallCoverRealization.smallCycle_realization_class D.coverData zs hz
  exact h.trans (SmallCoverRealization.subdivision_preserves_class (hitCycleMap r x n z) k)

/-- No additional realization-compatibility hypothesis is used. -/
theorem transitionH1_realization (a : hitSimplicialH1 r x n) :
    hitNerveToSingularH1 r x (targetDepth D) (transitionH1 D k hk a) =
      hitNerveToSingularH1 r x n a := by
  refine Submodule.Quotient.induction_on _ a ?_
  intro z
  exact transitionCycles_realization D k hk z

theorem transitionH1_realization_square :
    (hitNerveToSingularH1 r x (targetDepth D)).comp (transitionH1 D k hk) =
      hitNerveToSingularH1 r x n := by
  apply LinearMap.ext
  intro a
  exact transitionH1_realization D k hk a

/-- Every constructed transition can kill only classes whose actual
punctured-root singular realization is zero. -/
theorem transition_kernel_le_realization_kernel :
    LinearMap.ker (transitionH1 D k hk) ≤ LinearMap.ker (hitNerveToSingularH1 r x n) := by
  intro a ha
  change hitNerveToSingularH1 r x n a = 0
  rw [← transitionH1_realization D k hk a, show transitionH1 D k hk a = 0 from ha, map_zero]

/-- Combining the NEW no-false-killing result with B1C's simultaneous
whole-kernel annihilation gives exact kernel equality at one finite target. -/
theorem exists_stage_data_exact_realization_kernel
    (r : Fin 12) (x : rootContact r) (n lower : ℕ) :
    ∃ D : StageData r x n (max n lower), ∃ k : ℕ, ∃ hk : D.threshold ≤ k,
      LinearMap.ker (transitionH1 D k hk) = LinearMap.ker (hitNerveToSingularH1 r x n) := by
  obtain ⟨D,k,hk,hkill⟩ := exists_stage_data_annihilating_realization_kernel r x n lower
  exact ⟨D,k,hk,le_antisymm (transition_kernel_le_realization_kernel D k hk) hkill⟩

/-- Equality of any TWO original-stage classes is detected exactly by one
constructed finite target, after applying the actual realization maps. -/
theorem exists_stage_data_detecting_all_realized_equalities
    (r : Fin 12) (x : rootContact r) (n lower : ℕ) :
    ∃ D : StageData r x n (max n lower), ∃ k : ℕ, ∃ hk : D.threshold ≤ k,
      ∀ a b : hitSimplicialH1 r x n,
        transitionH1 D k hk a = transitionH1 D k hk b ↔
          hitNerveToSingularH1 r x n a = hitNerveToSingularH1 r x n b := by
  obtain ⟨D,k,hk,hker⟩ := exists_stage_data_exact_realization_kernel r x n lower
  refine ⟨D,k,hk,?_⟩
  intro a b
  have h : (a-b) ∈ LinearMap.ker (transitionH1 D k hk) ↔
      (a-b) ∈ LinearMap.ker (hitNerveToSingularH1 r x n) := by rw [hker]
  simpa only [LinearMap.mem_ker, map_sub, sub_eq_zero] using h

end UniformStage
end RauzyN4.PunctureGeometry
