import LiuLiuMath.CRC.Fibres
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Simultaneous recentering in a minimal isometric phase space

One translate must work for all members of both packets. The translation
may be chosen in the prescribed expanding window.
-/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC
open Filter Topology Set
variable {G Y ι : Type*} [MetricSpace G] [CompactSpace G]

structure Phase (G : Type*) [MetricSpace G] where
  move : ℝ → G → G
  add : ∀ t u x, move (t+u) x = move t (move u x)
  iso : ∀ t, Isometry (move t)
  minimal : ∀ x, DenseRange (fun t => move t x)

namespace Phase
variable (D : Phase G)

lemma uniform_visit (a : G) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ x, ∃ t : ℝ, |t| ≤ R ∧ dist (D.move t x) a < ε := by
  let U (t : ℝ) := D.move t ⁻¹' Metric.ball a ε
  have ho (t : ℝ) : IsOpen (U t) := Metric.isOpen_ball.preimage (D.iso t).continuous
  have hu : (univ : Set G) ⊆ ⋃ t, U t := by
    intro x _
    obtain ⟨t,ht⟩ := (D.minimal x).exists_mem_open Metric.isOpen_ball
      (Metric.nonempty_ball.mpr hε)
    exact mem_iUnion.mpr ⟨t,ht⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho hu
  obtain ⟨R,hR⟩ := (s.finite_toSet.image (fun t : ℝ => |t|)).bddAbove
  refine ⟨R,fun x => ?_⟩
  obtain ⟨t,ht,h⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  exact ⟨t,hR ⟨t,ht,rfl⟩,h⟩

theorem recenter (a : G) (ρ u r : ℝ) (hρ : 1 < ρ) (hr : 0 < r)
    (x : ℕ → G) :
    ∃ (m : ℕ → ℕ) (t : ℕ → ℝ), Tendsto m atTop atTop ∧
      (∀ n, |t n - ρ ^ (m n) * u| < ρ ^ (m n) * r) ∧
      Tendsto (fun n => D.move (t n) (x (m n))) atTop (𝓝 a) := by
  have chooseOne (n : ℕ) : ∃ (m : ℕ) (t : ℝ), n ≤ m ∧
      |t - ρ ^ m * u| < ρ ^ m * r ∧ dist (D.move t (x m)) a < 1 / ((n:ℝ)+1) := by
    obtain ⟨R,hR⟩ := D.uniform_visit a (show 0 < 1 / ((n:ℝ)+1) by positivity)
    obtain ⟨m,hm,hm'⟩ := ((eventually_ge_atTop n).and
      ((tendsto_pow_atTop_atTop_of_one_lt hρ).eventually (eventually_gt_atTop (R/r)))).exists
    obtain ⟨z,hz,hz'⟩ := hR (D.move (ρ ^ m * u) (x m))
    refine ⟨m,z + ρ ^ m * u,hm,?_,by rw [D.add]; exact hz'⟩
    rw [add_sub_cancel_right]
    exact hz.trans_lt ((div_lt_iff₀ hr).mp hm')
  choose m t hm ht hd using chooseOne
  refine ⟨m,t,tendsto_atTop_mono hm tendsto_id,ht,tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  exact squeeze_zero (fun _ => dist_nonneg) (fun i => (hd i).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

variable [TopologicalSpace Y] [CompactSpace Y] [FirstCountableTopology Y] [Finite ι]

theorem joint_limit (g : Y → G) (hg : Continuous g) (a : G)
    (ρ u r : ℝ) (hρ : 1 < ρ) (hr : 0 < r)
    (x : ℕ → ι → G) (i₀ : ι)
    (near : ∀ i, Tendsto (fun n => dist (x n i) (x n i₀)) atTop (𝓝 0))
    (y : ℕ → ℝ → ι → Y)
    (factor : ∀ n t i, g (y n t i) = D.move t (x n i)) :
    ∃ (m : ℕ → ℕ) (t : ℕ → ℝ) (z : ι → Y), Tendsto m atTop atTop ∧
      (∀ n, |t n - ρ ^ (m n) * u| < ρ ^ (m n) * r) ∧
      Tendsto (fun n => y (m n) (t n)) atTop (𝓝 z) ∧ ∀ i, g (z i) = a := by
  obtain ⟨m,t,hm,ht,h⟩ := D.recenter a ρ u r hρ hr (fun n => x n i₀)
  have hlim (i : ι) : Tendsto (fun n => g (y (m n) (t n) i)) atTop (𝓝 a) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hb := ((near i).comp hm).add (tendsto_iff_dist_tendsto_zero.mp h)
    rw [zero_add] at hb
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hb
    rw [factor]
    apply (dist_triangle _ (D.move (t n) (x (m n) i₀)) _).trans
    rw [(D.iso (t n)).dist_eq]
    exact le_rfl
  obtain ⟨z,φ,hφ,hz⟩ := CompactSpace.tendsto_subseq (fun n => y (m n) (t n))
  refine ⟨m ∘ φ,t ∘ φ,z,hm.comp hφ.tendsto_atTop,fun n => ht (φ n),hz,fun i => ?_⟩
  exact tendsto_nhds_unique (hg.continuousAt.tendsto.comp (tendsto_pi_nhds.mp hz i))
    ((hlim i).comp hφ.tendsto_atTop)

end Phase
end LiuLiuMath.CRC
