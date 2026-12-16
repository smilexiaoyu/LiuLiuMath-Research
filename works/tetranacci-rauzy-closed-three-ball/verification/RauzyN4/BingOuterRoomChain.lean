import RauzyN4.BingNearestOuterAdvance

noncomputable section
open Set Metric Topology Filter TopologicalSpace

namespace RauzyN4.BingOuterRoomChain
open BingOriginalSphereRetraction BingActualPairedStage BingNearestOuterAdvance
open BingGreedyChartChain (chart_solid)
open R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1700000

/-- All finite outer lists, all budgets and the initial chart are set before
recursion. Successive accesses to a center use the nearest point of the real
preceding carrier, which can differ from every preceding foot. -/
theorem build {a : E} (seed : Stage {a} univ) {𝓑 : Set (Set E)} (hb : IsTopologicalBasis 𝓑)
    {Ω : Set E} (hΩ : IsOpen Ω) (heΩ : range e ⊆ Ω) (Q : ℕ → Finset E)
    (hQ : ∀ n, (Q n : Set E) ⊆ range e) (α β : ℕ → ℝ) (hα : ∀ n, 0 < α n) (hβ : ∀ n, 0 < β n) :
    ∃ s : ℕ → Stage {a} univ, s 0 = seed ∧
      ∀ n, Nonempty (Batch 𝓑 Ω (s n) (s (n+1)) (Q n) (α n) (β n)) := by
  have step (n : ℕ) (s : Stage {a} univ) := nearest_successor s (Q n)
    (fun y hy hD => actualComplementPair.left_subset_compl (s.inside hD) (boundaryEmbedding_range.subset (hQ n hy)))
    hb hΩ heΩ (hα n) (hβ n)
  let s : ℕ → Stage {a} univ := fun n => Nat.rec seed (fun k t => (step k t).choose) n
  exact ⟨s,rfl,fun n => (step n (s n)).choose_spec⟩

/-- The existing two-sided uniform limit applied to these moving-front
batches, with a separate bound for each tail. The image of the closed ball
is exactly the closure of the union of the actual nested carriers. -/
theorem limit_of_control {a : E}
    {α β : ℕ → ℝ} {s : ℕ → Stage {a} univ}
    (sa : Summable α) (sb : Summable β)
    (nested : ∀ n, (s n).carrier ⊆ (s (n+1)).carrier)
    (df : ∀ n x, dist ((s n).chart x) ((s (n+1)).chart x) ≤ α n)
    (di : ∀ n y, dist ((s n).chart.symm y) ((s (n+1)).chart.symm y) ≤ β n) :
    ∃ H : E ≃ₜ E, TendstoUniformly (fun n => (s n).chart) H atTop ∧
      TendstoUniformly (fun n => (s n).chart.symm) H.symm atTop ∧
      (∀ n x, dist ((s n).chart x) (H x) ≤ ∑' k, α (n+k)) ∧
      (∀ n y, dist ((s n).chart.symm y) (H.symm y) ≤ ∑' k, β (n+k)) ∧
      H '' closedBall (0:E) 1 = closure (⋃ n, (s n).carrier) ∧
      H '' closedBall (0:E) 1 ⊆ euclideanTile := by
  have daf (n : ℕ) (x : E) := (df n x).trans (le_add_of_nonneg_right (dist_nonneg.trans (di n 0)))
  have dai (n : ℕ) (y : E) := (di n y).trans (le_add_of_nonneg_left (dist_nonneg.trans (df n 0)))
  obtain ⟨H,hF,hI,_⟩ := BingAmbientLimit.exists_homeomorph_of_summable_control (fun n => (s n).chart)
    (fun n => α n + β n) (sa.add sb) daf dai
  let D := ⋃ n, (s n).carrier
  let K := H '' closedBall (0:E) 1
  have closed : IsClosed K := ((isCompact_closedBall (0:E) 1).image H.continuous).isClosed
  have mono : Monotone (fun n => (s n).carrier) := monotone_nat_of_le_succ nested
  have subD : D ⊆ K := by
    intro y hy
    obtain ⟨n,hn⟩ := mem_iUnion.mp hy
    have mem (m : ℕ) (hm : n ≤ m) : (s m).chart.symm y ∈ closedBall (0:E) 1 := by
      have h : y ∈ (s m).carrier := mono hm hn
      rwa [← chart_solid (s m),(s m).chart.image_eq_preimage_symm] at h
    exact ⟨H.symm y,isClosed_closedBall.mem_of_tendsto (hI.tendsto_at y) (eventually_atTop.mpr ⟨n,mem⟩),
      H.apply_symm_apply y⟩
  have eqK : K = closure D := by
    apply Subset.antisymm _ (closure_minimal subD closed)
    rintro _ ⟨z,hz,rfl⟩
    apply isClosed_closure.mem_of_tendsto (hF.tendsto_at z)
    exact Eventually.of_forall (fun n => subset_closure (mem_iUnion.mpr ⟨n,(chart_solid (s n)).subset
      (mem_image_of_mem _ hz)⟩))
  have tile : D ⊆ euclideanTile := iUnion_subset (fun n y hy =>
    interior_subset (euclideanInside_eq_interior ▸ (s n).inside hy))
  exact ⟨H,hF,hI,(fun n x => dist_le_tsum_of_dist_le_of_tendsto α (fun k => df k x) sa (hF.tendsto_at x) n),
    (fun n y => dist_le_tsum_of_dist_le_of_tendsto β (fun k => di k y) sb (hI.tendsto_at y) n),
    eqK,eqK.subset.trans (closure_minimal tile euclideanTile_isClosed)⟩

theorem limit_of_batches {a : E} {𝓑 : Set (Set E)} {Ω : Set E}
    {Q : ℕ → Finset E} {α β : ℕ → ℝ} {s : ℕ → Stage {a} univ}
    (sa : Summable α) (sb : Summable β)
    (step : ∀ n, Nonempty (Batch 𝓑 Ω (s n) (s (n+1)) (Q n) (α n) (β n))) :
    ∃ H : E ≃ₜ E, TendstoUniformly (fun n => (s n).chart) H atTop ∧
      TendstoUniformly (fun n => (s n).chart.symm) H.symm atTop ∧
      (∀ n x, dist ((s n).chart x) (H x) ≤ ∑' k, α (n+k)) ∧
      (∀ n y, dist ((s n).chart.symm y) (H.symm y) ≤ ∑' k, β (n+k)) ∧
      H '' closedBall (0:E) 1 = closure (⋃ n, (s n).carrier) ∧
      H '' closedBall (0:E) 1 ⊆ euclideanTile := by
  let b (n : ℕ) := (step n).some
  exact limit_of_control sa sb (fun n => (b n).nested)
    (fun n x => (dist_comm _ _).trans_le ((b n).paid.forward x).le)
    (fun n y => (dist_comm _ _).trans_le ((b n).paid.inverse y).le)

end RauzyN4.BingOuterRoomChain
