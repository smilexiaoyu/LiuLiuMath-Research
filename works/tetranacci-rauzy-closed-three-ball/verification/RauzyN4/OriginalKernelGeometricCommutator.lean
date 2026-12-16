import RauzyN4.OriginalKernelCommutatorSupport
import RauzyN4.OriginalKernelFiniteCoverage

/-! Actual finite geometric refinement inside the same original kernel.

The finite commutator witnesses are produced first, then covered by genuine
small connected finite PL cores in the unchanged original open side.
Their ordinary source image contains the prescribed finite subgroup in its
OWN commutator.  No source coverage, nullhomotopy, perfect finite stage or
finite generation of the whole kernel is supplied by the caller.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalKernelGeometricCommutator
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal SameKernelCommutatorGoal
open MixedCoreGoal MixedTraceCarriedLoops
open OriginalKernelCommutatorSupport OriginalKernelFiniteCoverage

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- Every prescribed finite part of the same κ admits an actual finite
small-core source refinement at any positive scale.  The literal inclusion
of the prescribed generated subgroup into the produced ordinary source
image is zero after abelianization.  All source centers, actual connectors,
whole-source closed-side nullhomotopies and exact maps are outputs. -/
theorem original_finite_geometric_commutator_refinement
    (inside : Bool) (O : Set Space3) (hO : IsOpen O)
    (a : ↥(openSide inside ∩ O)) (ε : ℝ) (hε : 0 < ε)
    (S : Finset (localKernel inside O a)) :
    ∃ (m : ℕ) (C : Fin m → MultiCoreIn (openSide inside ∩ O))
      (centers : Fin m → ↥(closedSide inside ∩ O))
      (anchors : ∀ i, (C i).carrier)
      (connectors : ∀ i, Path a (ContinuousMap.inclusion (C i).inside (anchors i)))
      (φ : ∀ i, FundamentalGroup (C i).carrier (anchors i) →* localKernel inside O a),
      (∀ i, IsConnected (C i).carrier ∧
        (∀ z : (C i).carrier, dist (z : Space3) (centers i : Space3) < ε) ∧
        ((localInclusion inside O).comp (ContinuousMap.inclusion (C i).inside)).Nullhomotopic) ∧
      (∀ i, (localKernel inside O a).subtype.comp (φ i) =
        transportedMap (ContinuousMap.inclusion (C i).inside) (anchors i) (connectors i)) ∧
      (let J : Subgroup (localKernel inside O a) := Subgroup.closure
          {h | ∃ (i : Fin m) (γ : FundamentalGroup (C i).carrier (anchors i)), φ i γ = h};
        (∀ g ∈ S, g ∈ J) ∧
        Subgroup.closure (↑S : Set (localKernel inside O a)) ≤
          (commutator J).map J.subtype ∧
        ∃ hSJ : Subgroup.closure (↑S : Set (localKernel inside O a)) ≤ J,
          (Abelianization.of (G := J)).comp (Subgroup.inclusion hSJ) = 1) := by
  obtain ⟨T, hST, hsupport⟩ := original_finite_support_for_all_covers inside O hO a S
  obtain ⟨m, C, centers, anchors, connectors, φ, hgeometry, hactual, hcovered⟩ :=
    original_finite_core_coverage inside O hO a ε hε T
  let J : Subgroup (localKernel inside O a) := Subgroup.closure
    {h | ∃ (i : Fin m) (γ : FundamentalGroup (C i).carrier (anchors i)), φ i γ = h}
  have hTJ : (↑T : Set (localKernel inside O a)) ⊆ J :=
    fun g hg => hcovered g hg
  have hcomm : Subgroup.closure (↑S : Set (localKernel inside O a)) ≤
      (commutator J).map J.subtype := hsupport J hTJ
  have hSJ : Subgroup.closure (↑S : Set (localKernel inside O a)) ≤ J := by
    apply hcomm.trans
    rw [Subgroup.map_subtype_commutator]
    exact Subgroup.commutator_le_self J
  refine ⟨m, C, centers, anchors, connectors, φ, hgeometry, hactual, ?_⟩
  exact ⟨fun g hg => hSJ (Subgroup.subset_closure hg), hcomm, hSJ,
    inclusion_abelianized_eq_one_of_le_commutator hSJ hcomm⟩

end RauzyN4.OriginalKernelGeometricCommutator
