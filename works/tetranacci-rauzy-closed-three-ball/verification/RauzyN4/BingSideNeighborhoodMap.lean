import RauzyN4.BingSphereSidePush
import RauzyN4.BingSphereNeighborhoodRetraction
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic

/-!
Independent G1 research, 2026-11-17. NOT NATIVE VERIFIED.
Not part of the current 24-module checkpoint scope.

This composition removes the candidate side map from the input.  From the
original wild sphere embedding and original complement small-circle filling
it constructs an actual factorization V -> S^2 -> U on an actual ambient
open neighborhood V of the original sphere.  The resulting map is uniformly
close to the identity and lies in a prescribed open neighborhood W.

The map need not be injective.  The explicit S^2 factorization is retained
for the controlled fundamental-group kernel argument.  No candidate F, r,
ambient embedding extension, collar, or target kernel is supplied as input.
-/

noncomputable section
open Set Topology Metric
open scoped ContinuousMap

namespace RauzyN4.BingSideNeighborhoodMap

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000

abbrev Space3 := EuclideanSpace ℝ (Fin 3)
abbrev SourceSphere := ↥(Metric.sphere (0 : Space3) 1)

/-- An actual close map of an ambient sphere neighborhood into the exact
original side, factored through the standard two-sphere. -/
theorem exists_factored_side_map_in_neighborhood
    (e : C(SourceSphere, Space3)) (he : IsEmbedding e)
    (a : Space3) (ha : a ∈ (range e)ᶜ)
    (hfill : BingCircleControl.SmallCircleFilling (range e)ᶜ)
    {W : Set Space3} (hWo : IsOpen W) (hSW : range e ⊆ W)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ (V : Set Space3) (hSV : range e ⊆ V)
        (r : C(V, SourceSphere)) (F : C(SourceSphere, Space3)),
      IsOpen V ∧ V ⊆ W ∧
      (∀ q : SourceSphere, r ⟨e q, hSV ⟨q, rfl⟩⟩ = q) ∧
      range F ⊆ connectedComponentIn (range e)ᶜ a ∩ W ∧
      ∀ x : V, dist (F (r x)) (x : Space3) < epsilon := by
  obtain ⟨rho, hrho, hbuffer⟩ :=
    (isCompact_range e.continuous).exists_thickening_subset_open hWo hSW
  let eta := min (epsilon / 2) (rho / 2)
  have heta : 0 < eta := lt_min (half_pos hepsilon) (half_pos hrho)
  obtain ⟨F, hFU, hFclose⟩ :=
    BingSphereSidePush.exists_sphere_map_into_component e he a ha hfill heta
  have hFUW : range F ⊆ connectedComponentIn (range e)ᶜ a ∩ W := by
    rintro y ⟨q, rfl⟩
    refine ⟨hFU ⟨q, rfl⟩, hbuffer ?_⟩
    apply Metric.mem_thickening_iff.mpr
    refine ⟨e q, ⟨q, rfl⟩, ?_⟩
    have hsmall := (hFclose q).trans_le (min_le_right (epsilon / 2) (rho / 2))
    linarith
  obtain ⟨N, hSN, r, hNo, hr, hsmall⟩ :=
    BingSphereNeighborhoodRetraction.exists_small_open_neighborhood_retraction
      e he (half_pos hepsilon)
  let V := N ∩ W
  have hVN : V ⊆ N := inter_subset_left
  have hSV : range e ⊆ V := fun x hx => ⟨hSN hx, hSW hx⟩
  let j : C(V, N) := ⟨Set.inclusion hVN, continuous_inclusion hVN⟩
  refine ⟨V, hSV, r.comp j, F, hNo.inter hWo, inter_subset_right, ?_, hFUW, ?_⟩
  · intro q
    exact hr q
  · intro x
    calc
      dist (F ((r.comp j) x)) (x : Space3) ≤
          dist (F (r (j x))) (e (r (j x))) +
            dist (e (r (j x))) (x : Space3) := dist_triangle _ _ _
      _ < epsilon / 2 + epsilon / 2 :=
        add_lt_add ((hFclose (r (j x))).trans_le (min_le_left _ _)) (hsmall (j x))
      _ = epsilon := add_halves epsilon

end RauzyN4.BingSideNeighborhoodMap
