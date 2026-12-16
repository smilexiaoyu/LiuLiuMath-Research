import RauzyN4.OriginalKernelFiniteCoverage
import RauzyN4.OriginalKernelNullCoreTerminal

/-! Full same-kernel coverage by actual terminal reconstructions.

For each finite subset and each positive scale, the source cores are first
produced by actual compact-nullhomotopy subdivision and finite PL
neighborhoods. Their whole-source nullhomotopies then feed actual mixed
saturation in the same original ambient. All terminal factors embed in the
same original kernel, and their images together with the recorded actual
supplementary loops ordinarily cover the prescribed finite subset.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalKernelTerminalCoverage
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal SameKernelCommutatorGoal
open OriginalKernelTerminalCoverageGoal
open MixedCoreGoal MixedTraceCarriedLoops

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- The final coverage producer asks for no core, nullhomotopy, trace,
terminal, detector, source-image equation or source surjection. All of
these geometric source and terminal data are constructed internally. -/
theorem original_finite_terminal_coverage : FiniteOriginalKernelTerminalCoverage := by
  classical
  intro inside O hO a ε hε S
  obtain ⟨m, C, centers, anchors, connectors, φ, hgeometry, hactual, hcover⟩ :=
    OriginalKernelFiniteCoverage.original_finite_core_coverage inside O hO a ε hε S
  have hd (i : Fin m) :
      Nonempty (ActualNullCoreTerminalData inside O a (C i) (anchors i) (connectors i)) :=
    OriginalKernelNullCoreTerminal.original_null_source_terminal
      inside O hO a (C i) (hgeometry i).1 (hgeometry i).2.2 (anchors i) (connectors i)
  let d : ∀ i : Fin m,
      ActualNullCoreTerminalData inside O a (C i) (anchors i) (connectors i) :=
    fun i => Classical.choice (hd i)
  have heq (i : Fin m) : φ i = (d i).source := by
    apply MonoidHom.ext
    intro γ
    apply Subtype.ext
    change ((localKernel inside O a).subtype.comp (φ i)) γ =
      ((localKernel inside O a).subtype.comp (d i).source) γ
    rw [hactual i, (d i).source_actual]
  let J : Subgroup (localKernel inside O a) :=
    Subgroup.closure {h | ∃ i : Fin m, h ∈ (d i).generators}
  have hsource (i : Fin m) : (φ i).range ≤ J := by
    rw [heq i, (d i).source_range]
    apply Subgroup.closure_mono
    intro h hh
    exact ⟨i, hh⟩
  have hcombined :
      Subgroup.closure
        {h | ∃ (i : Fin m) (γ : FundamentalGroup (C i).carrier (anchors i)), φ i γ = h} ≤ J := by
    apply (Subgroup.closure_le _).mpr
    rintro h ⟨i, γ, rfl⟩
    exact hsource i ⟨γ, rfl⟩
  refine ⟨m, C, centers, anchors, connectors, d, hgeometry, ?_⟩
  intro g hg
  exact hcombined (hcover g hg)

/-- At every positive initial scale, the union of all actual reconstructed
terminal factor images and actual supplementary loops ordinarily generates
all of the SAME original kernel. This family need not be finite. -/
theorem original_all_scale_terminal_coverage : AllScaleOriginalKernelTerminalCoverage := by
  classical
  intro inside O hO a ε hε
  apply le_antisymm le_top
  intro g hg
  obtain ⟨m, C, centers, anchors, connectors, d, hgeometry, hcover⟩ :=
    original_finite_terminal_coverage inside O hO a ε hε {g}
  have hsub : {h | ∃ i : Fin m, h ∈ (d i).generators} ⊆
      actualSmallTerminalGenerators inside O a ε := by
    rintro h ⟨i, hi⟩
    exact ⟨C i, (hgeometry i).1, centers i, (hgeometry i).2.1,
      (hgeometry i).2.2, anchors i, connectors i, d i, hi⟩
  exact Subgroup.closure_mono hsub (hcover g (by simp))

theorem original_frozen_goal : FrozenOriginalKernelTerminalCoverageGoal :=
  ⟨original_finite_terminal_coverage, original_all_scale_terminal_coverage⟩

end RauzyN4.OriginalKernelTerminalCoverage
