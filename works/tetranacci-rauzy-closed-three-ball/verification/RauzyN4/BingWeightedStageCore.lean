import RauzyN4.BingGreedyBoundaryContact

noncomputable section
open Set Metric Topology Filter
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingWeightedStageCore
open BingOriginalSphereRetraction BingActualPairedStage R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false

/-- A real paired correction with both global displacement budgets. The forward
label error is nonincreasing; the inverse label error has a genuinely positive
uniform gain. The latter requirement excludes an iteration which only fixes the
original boundary in physical coordinates and never updates inverse coordinates. -/
def WeakAdvance {C W : Set E} (Ω : Set E) (s t : Stage C W) (α β : ℝ) : Prop :=
  (∃ H J : E ≃ₜ E, IsPLHomeomorphOn H univ univ ∧ IsPLHomeomorphOn J univ univ ∧
    EqOn H id ((euclideanInside ∩ W) \ C)ᶜ ∧
    EqOn J id (((s.chart.trans H) ⁻¹' Ω) \ closedBall (0:E) 1)ᶜ ∧
    t.carrier = H '' s.carrier ∧ t.chart = J.symm.trans (s.chart.trans H) ∧
    EqOn t.chart (s.chart.trans H) (closedBall (0:E) 1)) ∧
  (∀ x : E, dist (t.chart x) (s.chart x) < α) ∧
  (∀ y : E, dist (t.chart.symm y) (s.chart.symm y) < β) ∧
  (∀ p : S2, dist (t.chart p.val) (e p) ≤ dist (s.chart p.val) (e p)) ∧
  (∃ c > 0, ∀ p : S2,
    dist (t.chart.symm (e p)) p.val + c ≤ dist (s.chart.symm (e p)) p.val)

theorem of_advance {C W Ω : Set E} {s t : Stage C W} {α β : ℝ}
    (h : Advance Ω s t α β) : WeakAdvance Ω s t α β := by
  obtain ⟨b,hb,hgain⟩ := h.2.2.2.1
  exact ⟨h.1,h.2.1,h.2.2.1,fun p => by linarith [hgain p],h.2.2.2.2⟩

/-- The entire protected physical anchor retains its one source coordinate. -/
theorem anchor_coordinate {a : E} {W Ω : Set E} (s : ℕ → Stage {a} W)
    {α β : ℕ → ℝ}
    (step : ∀ n, WeakAdvance Ω (s n) (s (n+1)) (α n) (β n)) :
    ∃ z ∈ ball (0:E) 1, ∀ n, (s n).chart z = a := by
  have h := (s 0).core (mem_singleton a)
  rw [← BingGreedyChartChain.chart_solid (s 0), ← (s 0).chart.image_interior,
    interior_closedBall _ one_ne_zero] at h
  obtain ⟨z,hz,ha⟩ := h
  refine ⟨z,hz,?_⟩
  intro n
  induction n with
  | zero => exact ha
  | succ n ih =>
    obtain ⟨H,_,_,_,hfix,_,_,_,ht⟩ := (step n).1
    rw [ht (ball_subset_closedBall hz)]
    exact (congrArg H ih).trans (hfix (fun h => h.2 (mem_singleton a)))

/-- Compact support is retained for both coordinate corrections, even though
the common forward gain has been replaced by a weighted objective. -/
theorem fixed_outside {a : E} {K Ω : Set E} (hU : euclideanInside ⊆ K)
    (hΩ : Ω ⊆ K) (s : ℕ → Stage {a} univ) {α β : ℕ → ℝ}
    (step : ∀ n, WeakAdvance Ω (s n) (s (n+1)) (α n) (β n)) (n : ℕ) :
    EqOn (s n).chart (s 0).chart (((s 0).chart) ⁻¹' K)ᶜ := by
  intro x hx
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨H,J,_,_,hH,hJ,_,ht,_⟩ := (step n).1
    have hy : (s n).chart x ∉ K := ih ▸ hx
    have he : H ((s n).chart x) = (s n).chart x := hH (fun h => hy (hU h.1.1))
    have hj : J x = x := hJ (fun h => hy (he ▸ hΩ h.1))
    rw [ht]
    change H ((s n).chart (J.symm x)) = (s 0).chart x
    rw [show J.symm x = x from J.symm_apply_eq.mpr hj.symm, he, ih]

end RauzyN4.BingWeightedStageCore
