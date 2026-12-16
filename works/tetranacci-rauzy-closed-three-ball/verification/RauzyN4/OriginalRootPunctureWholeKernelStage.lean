import RauzyN4.OriginalRootPunctureClassAdaptedStageKernel

/-! One constructed whole-stage transition can annihilate a finite family of
realization-kernel classes simultaneously. Noetherianity then gives a single
transition annihilating the entire source-stage kernel. This is NOT yet a
realization-compatible directed system, or injectivity of a direct limit. -/
noncomputable section
open Set CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.PunctureGeometry.UniformStage
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable {r : Fin 12} {x : rootContact r} {n floor : ℕ}

theorem transitionH1_kills_of_fill (D : StageData r x n floor)
    (k : ℕ) (hk : D.threshold ≤ k) (z : HitRelationCycles r x n)
    (b : (integralSingularChains (Puncture r x)).X 2)
    (hb : integralSingularSubdivisionIterate 2 k b ∈
      integralSingularSmallChains 2 D.coverData.openSet)
    (hboundary : (integralSingularChains (Puncture r x)).d 2 1 b =
      hitEdgeChainMap r x n z.val) :
    transitionH1 D k hk (Submodule.Quotient.mk z) = 0 := by
  change (DowkerOne.cycleBoundaries (HitRelation r x (targetDepth D))).mkQ
    (transitionCycles D k hk z) = 0
  apply (Submodule.Quotient.mk_eq_zero
    (DowkerOne.cycleBoundaries (HitRelation r x (targetDepth D)))).mpr
  change transition1 D k z.val ∈ LinearMap.range
    (DowkerOne.d2 (HitRelation r x (targetDepth D)))
  refine ⟨D.coverData.triangleChainMap (integralSingularSubdivisionIterate 2 k b), ?_⟩
  change DowkerOne.d2 (HitRelation r x D.coverData.HitDepth)
      (D.coverData.triangleChainMap (integralSingularSubdivisionIterate 2 k b)) =
    D.coverData.edgeChainMap
      (integralSingularSubdivisionIterate 1 k (hitEdgeChainMap r x n z.val))
  apply (SmallCoverBoundary.triangle_square_on_small D.coverData _ hb).trans
  rw [integralSingularSubdivisionIterate_boundary, hboundary]

theorem exists_stage_data_killing_finite_family {J : Type} [Finite J]
    (r : Fin 12) (x : rootContact r) (n lower : ℕ)
    (a : J → hitSimplicialH1 r x n)
    (ha : ∀ j, hitNerveToSingularH1 r x n (a j) = 0) :
    ∃ D : StageData r x n (max n lower), ∃ k : ℕ, ∃ hk : D.threshold ≤ k,
      ∀ j, transitionH1 D k hk (a j) = 0 := by
  let W (j : J) := hitKernelGeometricZeroWitness r x n (a j) (ha j)
  let E := stageDataWithExtras r x n (max n lower)
    (fun _ : J => 2) (fun j : J => oldRealizedFill (W j))
  let D := forgetStageExtras r x n (max n lower)
    (fun _ : J => 2) (fun j : J => oldRealizedFill (W j)) E
  refine ⟨D, E.threshold, le_rfl, ?_⟩
  intro j
  have hb : integralSingularSubdivisionIterate 2 E.threshold (oldRealizedFill (W j)) ∈
      integralSingularSmallChains 2 D.coverData.openSet :=
    E.small E.threshold le_rfl (.inr j)
  have hz := transitionH1_kills_of_fill D E.threshold le_rfl (W j).oldCycle
    (oldRealizedFill (W j)) hb (oldRealizedFill_boundary (W j))
  exact (congrArg (transitionH1 D E.threshold le_rfl) (W j).old_class).symm.trans hz

theorem realization_kernel_fg (r : Fin 12) (x : rootContact r) (n : ℕ) :
    (LinearMap.ker (hitNerveToSingularH1 r x n)).FG := by
  letI : Finite (DowkerOne.Edge (HitRelation r x n)) := DowkerOne.finite_edges _
  letI : Fintype (DowkerOne.Edge (HitRelation r x n)) := Fintype.ofFinite _
  letI : Module.Finite ℤ (HitC1 r x n) := inferInstance
  letI : IsNoetherian ℤ (HitC1 r x n) := inferInstance
  letI : IsNoetherian ℤ (HitRelationCycles r x n) := inferInstance
  letI : IsNoetherian ℤ (hitSimplicialH1 r x n) := inferInstance
  exact IsNoetherian.noetherian _

/-- One whole-stage geometric construction kills the ENTIRE source realization
kernel, not just one class. The target may be required to exceed any numerical
lower depth. This is only kernel containment until realization compatibility
and directed-system composition have been separately established. -/
theorem exists_stage_data_annihilating_realization_kernel
    (r : Fin 12) (x : rootContact r) (n lower : ℕ) :
    ∃ D : StageData r x n (max n lower), ∃ k : ℕ, ∃ hk : D.threshold ≤ k,
      LinearMap.ker (hitNerveToSingularH1 r x n) ≤
        LinearMap.ker (transitionH1 D k hk) := by
  classical
  obtain ⟨S, hS⟩ := realization_kernel_fg r x n
  have hgen : ∀ j : S, hitNerveToSingularH1 r x n j.val = 0 := by
    intro j
    have hj : j.val ∈ LinearMap.ker (hitNerveToSingularH1 r x n) := by
      rw [← hS]
      exact Submodule.subset_span j.property
    exact hj
  obtain ⟨D, k, hk, hkill⟩ := exists_stage_data_killing_finite_family
    r x n lower (fun j : S => j.val) hgen
  refine ⟨D, k, hk, ?_⟩
  rw [← hS]
  apply Submodule.span_le.mpr
  intro z hz
  exact hkill ⟨z,hz⟩

end RauzyN4.PunctureGeometry.UniformStage
