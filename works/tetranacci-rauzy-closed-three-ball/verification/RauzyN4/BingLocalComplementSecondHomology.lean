import RauzyN4.BingEuclideanComplementSecondHomology
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic

/-!
Independent research continuation, 2026-11-17. NOT NATIVE VERIFIED.
This file is separate from the currently compiling B14 scope.

The original arbitrary embedded two-sphere supplies one positive radius
before the center and component are chosen. For every smaller positive
radius, every actual component of the small-ball complement has zero
integral second singular homology. No homology hypothesis, Alexander
duality certificate, local flatness, PL approximation, or sphere theorem
is supplied by the caller.

Two actual distinct points of the embedded sphere prevent the whole sphere
from fitting in any such small ball. Its union with the ball's exterior is
therefore closed, connected, and unbounded. The actual compactification
producer gives homology zero for its complement, and a continuous component
retraction gives the final component statement.
-/

noncomputable section
open Set Topology Metric
open DifferentialGeometry.Topology
open scoped ContinuousMap

namespace RauzyN4.BingLocalComplementSecondHomology

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

abbrev Space3 := EuclideanSpace ℝ (Fin 3)
abbrev SourceSphere := ↥(Metric.sphere (0 : Space3) 1)

private theorem isConnected_compl_ball (c : Space3) {r : ℝ} (hr : 0 < r) :
    IsConnected (ball c r)ᶜ := by
  let F : Space3 × ℝ → Space3 := fun p => c + p.2 • p.1
  have heq : F '' (sphere (0 : Space3) 1 ×ˢ Ici r) = (ball c r)ᶜ := by
    apply Subset.antisymm
    · rintro _ ⟨⟨v, t⟩, ⟨hv, ht⟩, rfl⟩
      have htpos : 0 < t := hr.trans_le ht
      have hvn : ‖v‖ = 1 := by simpa [mem_sphere_iff_norm] using hv
      simpa [F, mem_ball, dist_eq_norm, norm_smul, abs_of_pos htpos, hvn] using ht
    · intro y hy
      have hnr : r ≤ ‖y - c‖ := by simpa [mem_ball, dist_eq_norm] using hy
      have hn : 0 < ‖y - c‖ := hr.trans_le hnr
      refine ⟨(‖y - c‖⁻¹ • (y - c), ‖y - c‖), ⟨?_, hnr⟩, ?_⟩
      · simp [mem_sphere_iff_norm, norm_smul, hn.ne']
      · dsimp only [F]
        rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
        abel
  rw [← heq]
  have hdim : 1 < Module.rank ℝ Space3 := by
    rw [← Module.finrank_eq_rank]
    norm_num [Space3]
  exact (((isPathConnected_sphere hdim (0 : Space3) zero_le_one).prod
    ((convex_Ici r).isPathConnected ⟨r, mem_Ici.mpr le_rfl⟩)).image (by fun_prop)).isConnected

/-- Uniform local H₂ vanishing for the actual complement of the original
embedded sphere. The radius is selected before every center, radius, and
component point; only the original embedding is an input. -/
theorem exists_uniform_radius_component_second_homology_subsingleton
    (e : C(SourceSphere, Space3)) (he : IsEmbedding e) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ → ∀ c x : Space3,
      x ∈ (range e)ᶜ ∩ ball c r →
      Subsingleton (integralSingularHomology 2
        (connectedComponentIn ((range e)ᶜ ∩ ball c r) x)) := by
  classical
  let p : SourceSphere := ⟨PiLp.single 2 (0 : Fin 3) (1 : ℝ), by simp⟩
  let q : SourceSphere := ⟨PiLp.single 2 (0 : Fin 3) (-1 : ℝ), by simp⟩
  have hpq : p ≠ q := by
    intro h
    have hcoord := congrArg (fun z : SourceSphere => (z.val : Space3) 0) h
    norm_num [p, q] at hcoord
  have hepq : e p ≠ e q := fun h => hpq (he.injective h)
  have hD : 0 < dist (e p) (e q) := dist_pos.mpr hepq
  refine ⟨dist (e p) (e q) / 4, div_pos hD (by norm_num), ?_⟩
  intro r hr hrsmall c x hx
  let M := range e ∪ (ball c r)ᶜ
  have hSc : IsClosed (range e) := (isCompact_range e.continuous).isClosed
  letI : SimplyConnectedSpace SourceSphere := sphereTwoSimplyConnectedSpace
  have hSconn : IsConnected (range e) := isConnected_range e.continuous
  have hmeet : (range e ∩ (ball c r)ᶜ).Nonempty := by
    by_cases hp : e p ∈ ball c r
    · refine ⟨e q, ⟨q, rfl⟩, ?_⟩
      intro hq
      have hpdist : dist (e p) c < r := hp
      have hqdist : dist c (e q) < r := by
        rw [dist_comm]
        exact Metric.mem_ball.mp hq
      have htriangle := dist_triangle (e p) c (e q)
      linarith
    · exact ⟨e p, ⟨p, rfl⟩, hp⟩
  have hMc : IsClosed M := hSc.union isOpen_ball.isClosed_compl
  have hMconn : IsConnected M :=
    IsConnected.union hmeet hSconn (isConnected_compl_ball c hr)
  have hMunbounded : ¬ Bornology.IsBounded M := by
    intro hb
    have hout : Bornology.IsBounded ((ball c r)ᶜ) := hb.subset subset_union_right
    have hall := (isBounded_ball : Bornology.IsBounded (ball c r)).union hout
    apply NormedSpace.unbounded_univ ℝ Space3
    simpa only [union_compl_self] using hall
  have hOeq : Mᶜ = (range e)ᶜ ∩ ball c r := by
    ext z
    simp only [M, mem_compl_iff, mem_union, mem_inter_iff, not_or, not_not]
  have hH : Subsingleton (integralSingularHomology 2 ↥((range e)ᶜ ∩ ball c r)) := by
    rw [← hOeq]
    exact BingEuclideanComplementSecondHomology.complement_second_homology_subsingleton_of_closed_connected_unbounded
      M hMc hMconn hMunbounded
  exact BingEuclideanComplementSecondHomology.component_homology_subsingleton_of_open
    ((range e)ᶜ ∩ ball c r) (hSc.isOpen_compl.inter isOpen_ball) x hx 2 hH

end RauzyN4.BingLocalComplementSecondHomology
