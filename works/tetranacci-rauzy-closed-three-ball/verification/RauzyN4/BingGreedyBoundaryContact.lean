import RauzyN4.BingGreedyChartChain
import RauzyN4.BingReconstructionCompactness

noncomputable section
open Set Metric Topology Filter
namespace RauzyN4.BingGreedyBoundaryContact
open BingOriginalSphereRetraction BingActualPairedStage R148ActualEuclideanBoundarySphere
open BingAnchorChartDegree BingGreedyChartChain BingReconstructionCompactness

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000

/-- Both coordinate corrections are invisible outside the original compact
working region and its preimage under the initial chart. -/
theorem fixed_outside {a : E} {K Ω : Set E} (hU : euclideanInside ⊆ K) (hΩ : Ω ⊆ K)
    (s : ℕ → Stage {a} univ) {α β : ℕ → ℝ}
    (step : ∀ n, Advance Ω (s n) (s (n+1)) (α n) (β n)) (n : ℕ) :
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

/-- Select a correctly oriented actual chain on one common working ball.
With both stage-independent moduli it has a subsequence of original charts with
summable forward and inverse increments and an actual original boundary contact. -/
theorem original_chain {a o : E} (ha : a ∈ euclideanInside) {R α β : ℝ}
    (hwork : euclideanTile ⊆ ball o R) (hα : 0 < α) (hβ : 0 < β) :
    ∃ (s : ℕ → Stage {a} univ) (r : ℕ → ℝ),
      chartWinding (s 0) = winding (originalAt ha) ∧ Summable r ∧ (∀ n, 0 < r n) ∧
      (∀ n, Advance (ball o R) (s n) (s (n+1)) α β ∧ Gain (s n) (s (n+1)) (r n)) ∧
      (∀ n (t : Stage {a} univ) d, Advance (ball o R) (s n) t α β → Gain (s n) t d → d/2 ≤ r n) ∧
      (UniformEquicontinuous (fun (n : ℕ) (x : (s 0).chart ⁻¹' closedBall o R) => (s n).chart x) →
       UniformEquicontinuous (fun (n : ℕ) (x : closedBall o R) => (s n).chart.symm x) →
       ∃ (σ : ℕ → ℕ) (H : E ≃ₜ E) (u : ℕ → ℝ), StrictMono σ ∧ Summable u ∧
         (∀ n x, dist ((s (σ n)).chart x) ((s (σ (n+1))).chart x) ≤ u n) ∧
         (∀ n y, dist ((s (σ n)).chart.symm y) ((s (σ (n+1))).chart.symm y) ≤ u n) ∧
         TendstoUniformly (fun n => (s (σ n)).chart) H atTop ∧
         TendstoUniformly (fun n => (s (σ n)).chart.symm) H.symm atTop ∧
         ∃ p q : S2, H p.val = e q) := by
  have hwin : range e ⊆ ball o R := boundaryEmbedding_range_eq_frontier ▸
    (euclideanTile_isCompact.isClosed.frontier_subset.trans hwork)
  obtain ⟨seed⟩ := initial_stage isCompact_singleton (singleton_subset_iff.mpr ha) isOpen_univ (subset_univ _)
  obtain ⟨good,_,_,_,hd,_⟩ := oriented_seeds seed
  obtain ⟨s,r,h0,hp,hsum,hs,hbest⟩ := exists_chain good isCompact_singleton isOpen_univ isOpen_ball hwin hα hβ
  refine ⟨s,r,h0 ▸ hd,hsum,hp,hs,hbest,?_⟩
  intro mf mi
  let K := closedBall o R
  let S := (s 0).chart ⁻¹' K
  have out := fixed_outside (a := a) ((euclideanInside_eq_interior ▸ interior_subset).trans
    (hwork.trans ball_subset_closedBall)) ball_subset_closedBall s (fun n => (hs n).1)
  have book := fun n => working_pair_of_exterior (s 0).chart (s n).chart K (out n)
  obtain ⟨σ,hσ,f,g,hf,hi⟩ := same_subsequence_of_two_moduli (fun n => (s n).chart) (s 0).chart
    ((s 0).chart.isCompact_preimage.mpr (isCompact_closedBall o R)) (isCompact_closedBall o R)
    (fun n => (book n).1) (fun n => (book n).2.1) out (fun n => (book n).2.2) mf mi
  obtain ⟨τ,hτ,df,di⟩ := geometric_subsequence (fun n => (s (σ n)).chart) hf hi
  let ρ := σ ∘ τ
  have hm : StrictMono ρ := hσ.comp hτ
  let u (n : ℕ) := 2 * BingCofinalDenseCrossings.accuracy 1 n
  have hu : Summable u := (BingCofinalDenseCrossings.summable_accuracy 1).mul_left 2
  obtain ⟨H,hF,hI,_⟩ := BingAmbientLimit.exists_homeomorph_of_summable_control
    (fun n => (s (ρ n)).chart) u hu df di
  exact ⟨ρ,H,u,hm,hu,df,di,hF,hI,subsequential_boundary_contact isOpen_ball hwin hα hβ
    s r hsum (fun n => (hs n).1) hbest ρ hm.tendsto_atTop H hF hI⟩

end RauzyN4.BingGreedyBoundaryContact
