import RauzyN4.AnnularCocycleHomology
import RauzyN4.ContinuousFreeLoopWalk

/-!
The high-Betti-number annular covering step with all monodromy choices
made internally.  No cocycle, walk representative, or end lift is an
input: the specified original continuous annulus is lifted pointwise.
-/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularBettiCover

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem exists_connected_double_cover_lifting_annulus
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [ConnectedSpace K.space]
    (hbetti : 2 ≤ DifferentialGeometry.Homology.bettiNumber (ZMod 2) (TopCat.of K.space) 1)
    (H : C(I × loopCircle, K.space)) :
    ∃ ε : SimplicialBoolCocycle K,
      ¬ ε.IsCoboundary ∧
      ConnectedSpace ε.toBoolCocycle.toFiberBundleCore.TotalSpace ∧
      IsCoveringMap ε.toBoolCocycle.toFiberBundleCore.proj ∧
      (∀ x : K.space, Nat.card (ε.toBoolCocycle.toFiberBundleCore.proj ⁻¹' {x}) = 2) ∧
      ∃ ell : C(loopCircle, ε.toBoolCocycle.toFiberBundleCore.TotalSpace),
        ∃ L : C(I × loopCircle, ε.toBoolCocycle.toFiberBundleCore.TotalSpace),
          (∀ q, ε.toBoolCocycle.toFiberBundleCore.proj (L q) = H q) ∧
          (∀ z, L (1, z) = ell z) ∧
          (∀ z, ε.toBoolCocycle.toFiberBundleCore.proj (ell z) = H (1, z)) := by
  obtain ⟨u, p, hrep⟩ := ContinuousFreeLoopWalk.exists_closedWalk_representative
    (AnnularCocycleChoice.lateLoop H)
  obtain ⟨ε, hε, hzero⟩ :=
    AnnularCocycleHomology.exists_noncoboundary_zero_monodromy_of_betti_ge_two K hbetti p
  obtain ⟨ell, L, hL, hlate, hell⟩ :=
    AnnularCocycleChoice.exists_annular_lift_of_zero_monodromy ε H p hrep hzero
  exact ⟨ε, hε, ε.connectedSpace_iff.mpr hε, ε.isCoveringMap, ε.card_fiber,
    ell, L, hL, hlate, hell⟩

end RauzyN4.AnnularBettiCover
