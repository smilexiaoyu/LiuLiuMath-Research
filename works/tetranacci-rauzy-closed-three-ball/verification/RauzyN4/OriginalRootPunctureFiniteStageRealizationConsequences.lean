import RauzyN4.OriginalRootPunctureStageRealizationCompatibility

/-! Finite-family existence and postcomposition equality for the actual
realization maps. These are NOT a constructed coherent directed system or
a computation of the punctured-root H1 by intrinsic point type. -/
noncomputable section
open Set CategoryTheory AlgebraicTopology ContinuousMap Module
open DifferentialGeometry.Topology
namespace RauzyN4.PunctureGeometry
set_option autoImplicit false
set_option maxHeartbeats 10000000

namespace UniformStage

/-- Every finite collection of actual cycles has representatives in ONE
finite hit stage beyond any prescribed numerical depth. -/
theorem finite_cycles_have_common_stage {J : Type} [Finite J]
    (r : Fin 12) (x : rootContact r) (lower : ℕ)
    (z : J → integralSingularCycles 0 (Puncture r x)) :
    ∃ m : ℕ, lower ≤ m ∧ ∃ a : J → hitSimplicialH1 r x m,
      ∀ j, hitNerveToSingularH1 r x m (a j) =
        integralSingularCycleClass 0 (Puncture r x) (z j) := by
  let E := uniformSmallFamily (fun _ : J => 1) (fun j => (z j).val) lower
  let zs (j : J) := SmallCoverRealization.subdividedCycle (z j) E.threshold
  have hsmall (j : J) : (zs j).val ∈ integralSingularSmallChains 1 E.coverData.openSet :=
    E.small E.threshold le_rfl j
  refine ⟨E.coverData.HitDepth, ?_,
    fun j => SmallCoverBoundary.smallCycleToHitClass E.coverData (zs j) (hsmall j), ?_⟩
  · have h := E.depth_ge
    change lower ≤ 16 * E.coverData.depth
    omega
  · intro j
    exact (SmallCoverRealization.smallCycleToHitClass_realization E.coverData (zs j) (hsmall j)).trans
      (SmallCoverRealization.subdivision_preserves_class (z j) E.threshold)

/-- Joint finite-stage representation of a FINITE family of actual singular
H1 classes. The theorem does not assert surjectivity at one fixed stage. -/
theorem finite_classes_have_common_stage {J : Type} [Finite J]
    (r : Fin 12) (x : rootContact r) (lower : ℕ)
    (a : J → integralSingularHomology 1 (Puncture r x)) :
    ∃ m : ℕ, lower ≤ m ∧ ∃ b : J → hitSimplicialH1 r x m,
      ∀ j, hitNerveToSingularH1 r x m (b j) = a j := by
  choose z hz using fun j => integralSingularCycleClass_surjective 0 (Puncture r x) (a j)
  obtain ⟨m,hm,b,hb⟩ := finite_cycles_have_common_stage r x lower z
  exact ⟨m,hm,b,fun j => (hb j).trans (hz j)⟩

theorem every_class_has_arbitrarily_deep_stage_representative
    (r : Fin 12) (x : rootContact r) (lower : ℕ)
    (a : integralSingularHomology 1 (Puncture r x)) :
    ∃ m : ℕ, lower ≤ m ∧ ∃ b : hitSimplicialH1 r x m,
      hitNerveToSingularH1 r x m b = a := by
  obtain ⟨m,hm,b,hb⟩ := finite_classes_have_common_stage r x lower (fun _ : Unit => a)
  exact ⟨m,hm,b (),hb ()⟩

/-- Two parallel integer-linear maps with equal ACTUAL realization become
literally equal after one constructed whole-stage postcomposition. This is
a proved equality lemma, not an assumed refinement/composition law. -/
theorem exists_stage_equalizing_realization_equal_maps
    {M : Type} [AddCommGroup M] [Module ℤ M]
    (r : Fin 12) (x : rootContact r) (m lower : ℕ)
    (f g : M →ₗ[ℤ] hitSimplicialH1 r x m)
    (hfg : (hitNerveToSingularH1 r x m).comp f = (hitNerveToSingularH1 r x m).comp g) :
    ∃ D : StageData r x m (max m lower), ∃ k : ℕ, ∃ hk : D.threshold ≤ k,
      (transitionH1 D k hk).comp f = (transitionH1 D k hk).comp g := by
  obtain ⟨D,k,hk,hker⟩ := exists_stage_data_exact_realization_kernel r x m lower
  refine ⟨D,k,hk,?_⟩
  apply LinearMap.ext
  intro a
  have hr : hitNerveToSingularH1 r x m (f a - g a) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr (LinearMap.congr_fun hfg a)
  have ht : f a - g a ∈ LinearMap.ker (transitionH1 D k hk) := by
    rw [hker]
    exact hr
  change transitionH1 D k hk (f a - g a) = 0 at ht
  change transitionH1 D k hk (f a) = transitionH1 D k hk (g a)
  exact sub_eq_zero.mp ((transitionH1 D k hk).map_sub (f a) (g a) ▸ ht)

end UniformStage
end RauzyN4.PunctureGeometry
