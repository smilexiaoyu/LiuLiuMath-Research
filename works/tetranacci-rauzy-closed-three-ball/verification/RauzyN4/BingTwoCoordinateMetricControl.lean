import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic

/-!
Research candidate; native elaboration and foundation audit are pending.

The metric part of proper sphere neighborhoods is proved independently
of every PL or simplicial-complex hypothesis.  A point in an open set
has a smaller open neighborhood whose arbitrary subsets have small
diameter in both the current and a prescribed inverse coordinate map.
This statement does not construct a geometric ball or proper disk.
-/

noncomputable section
open Set Metric Topology

namespace RauzyN4.BingTwoCoordinateMetricControl

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000

private theorem diameter_lt_of_subset_quarter_ball
    {X : Type*} [PseudoMetricSpace X] {P : Set X} {x : X}
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hPball : P ⊆ ball x (epsilon / 4)) : Metric.diam P < epsilon := by
  have hdiam : Metric.diam P ≤ epsilon / 2 := by
    apply Metric.diam_le_of_forall_dist_le
      (div_nonneg hepsilon.le (by norm_num : (0 : ℝ) ≤ 2))
    intro y hy z hz
    have hy' : dist y x < epsilon / 4 := hPball hy
    have hz' : dist z x < epsilon / 4 := hPball hz
    have ht := dist_triangle_right y z x
    linarith only [hy', hz', ht]
  exact hdiam.trans_lt (by linarith only [hepsilon])

/-- An actual open neighborhood controls both coordinate diameters of
every subset, without any geometric assumption on that subset. -/
theorem exists_open_neighborhood_controlling_two_diameters
    {X : Type*} [PseudoMetricSpace X] (h : X ≃ₜ X)
    {W : Set X} (hW : IsOpen W) {x : X} (hxW : x ∈ W)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ W ∧
      ∀ P : Set X, P ⊆ U →
        Metric.diam P < epsilon ∧ Metric.diam (h.symm '' P) < epsilon := by
  let U : Set X := W ∩
    (ball x (epsilon / 4) ∩ h.symm ⁻¹' ball (h.symm x) (epsilon / 4))
  have hU : IsOpen U :=
    hW.inter (isOpen_ball.inter (isOpen_ball.preimage h.symm.continuous))
  have hquarter : 0 < epsilon / 4 := div_pos hepsilon (by norm_num)
  have hxU : x ∈ U := ⟨hxW, mem_ball_self hquarter, mem_ball_self hquarter⟩
  refine ⟨U, hU, hxU, inter_subset_left, ?_⟩
  intro P hPU
  have hPball : P ⊆ ball x (epsilon / 4) := fun y hy => (hPU hy).2.1
  have hpreBall : h.symm '' P ⊆ ball (h.symm x) (epsilon / 4) := by
    rintro y ⟨v, hv, rfl⟩
    exact (hPU hv).2.2
  exact ⟨diameter_lt_of_subset_quarter_ball hepsilon hPball,
    diameter_lt_of_subset_quarter_ball hepsilon hpreBall⟩

end RauzyN4.BingTwoCoordinateMetricControl
