import RauzyN4.BingPointwiseLoopAnnulus
import Mathlib.Topology.MetricSpace.Thickening

/-!
The actual pointwise-controlled annulus construction gives its range-controlled
form with the identical original public hypotheses and quantifier order.
Every point of the homotopy is within epsilon of the original loop at the
same parameter, hence lies in the literal epsilon-thickening of its range.
The earlier independent finite-ladder proof is retained in research history.
No homotopy, compatible pieces, or nullity certificate is a caller input.
-/

noncomputable section
open Set Topology Metric
open DifferentialGeometry.Topology
open scoped ContinuousMap

namespace RauzyN4.BingControlledLoopAnnulus

set_option autoImplicit false
set_option Elab.async false

variable {Y : Type*} [MetricSpace Y]

theorem exists_uniform_close_loop_homotopy
    {U K : Set Y}
    (hpaths : ∀ eta : ℝ, 0 < eta →
      ∃ rho : ℝ, 0 < rho ∧ rho ≤ eta ∧
        ∀ p ∈ K, ∀ x y : Y,
          x ∈ U ∩ ball p rho → y ∈ U ∩ ball p rho →
            JoinedIn (U ∩ ball p eta) x y)
    (hfill : BingCircleControl.SmallCircleFilling U)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ epsilon ∧
      ∀ gamma0 gamma1 : C(loopCircle, Y),
        range gamma0 ⊆ U ∩ K → range gamma1 ⊆ U →
        (∀ z, dist (gamma0 z) (gamma1 z) < delta) →
        ∃ H : gamma0.Homotopy gamma1,
          ∀ z : unitInterval × loopCircle,
            H z ∈ U ∩ Metric.thickening epsilon (range gamma0) := by
  obtain ⟨delta, hd, hde, hchoose⟩ :=
    BingPointwiseLoopAnnulus.exists_uniform_pointwise_close_loop_homotopy
      hpaths hfill hepsilon
  refine ⟨delta, hd, hde, ?_⟩
  intro gamma0 gamma1 hgamma0 hgamma1 hclose
  obtain ⟨H, hH⟩ := hchoose gamma0 gamma1 hgamma0 hgamma1 hclose
  refine ⟨H, ?_⟩
  intro z
  exact ⟨(hH z).1, Metric.mem_thickening_iff.mpr
    ⟨gamma0 z.2, ⟨z.2, rfl⟩, (hH z).2⟩⟩

end RauzyN4.BingControlledLoopAnnulus
