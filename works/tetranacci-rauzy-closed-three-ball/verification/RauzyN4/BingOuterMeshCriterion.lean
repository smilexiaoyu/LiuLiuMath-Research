import RauzyN4.BingOuterRoomChain

noncomputable section
open Set Metric Topology Filter TopologicalSpace
open DifferentialGeometry.Topology

namespace RauzyN4.BingOuterMeshCriterion
open BingOriginalSphereRetraction BingActualPairedStage BingCoupledCaptureBudget
open BingGreedyChartChain (chart_solid)
open R148ActualEuclideanBoundarySphere R148ActualSphereCompactification TetranacciFixedWord

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000

def HitsAll {a : E} (𝓑 : Set (Set E)) (s : ℕ → Stage {a} univ) : Prop :=
  ∀ O ∈ 𝓑, (O ∩ euclideanInside).Nonempty → ∃ n, (O ∩ (s n).carrier).Nonempty

/-- Only finite tests are required at a successful precision. Both tolerances
in this definition refer to the same level of the same actual chain. -/
def MeshTest {a : E} (Q : ℕ → Finset E) (μ : ℕ → ℝ) (s : ℕ → Stage {a} univ) : Prop :=
  ∀ ε > 0, ∃ n, μ n < ε ∧ ∀ q ∈ Q n, infDist q (s (n+1)).carrier < ε

theorem tile_of_boundary_covered (H : E ≃ₜ E) (inside : H '' closedBall (0:E) 1 ⊆ euclideanTile)
    (boundary : range e ⊆ H '' closedBall (0:E) 1) :
    H '' closedBall (0:E) 1 = euclideanTile := by
  let K := H '' closedBall (0:E) 1
  have std : IsPreconnected ((closedBall (0:E) 1)ᶜ) := by
    have h := radial_band_preconnected (I := Ioi (1:ℝ)) isPreconnected_Ioi (fun _ hh => one_pos.trans hh)
    have eq : {z : E | ‖z‖ ∈ Ioi (1:ℝ)} = (closedBall (0:E) 1)ᶜ := by
      ext x
      simp
    exact eq ▸ h
  have conn : IsPreconnected Kᶜ := by
    have h := std.image H H.continuous.continuousOn
    rwa [H.image_compl] at h
  have cov : Kᶜ ⊆ euclideanOutside ∪ euclideanInside := by
    rw [union_comm,euclideanInside_union_outside]
    exact compl_subset_compl.mpr (boundaryEmbedding_range.symm.subset.trans boundary)
  obtain ⟨p,hp⟩ := euclideanOutside_isConnected.nonempty
  have hpK : p ∈ Kᶜ := fun h => (euclideanOutside_eq_compl.subset hp) (inside h)
  have out : Kᶜ ⊆ euclideanOutside := conn.subset_left_of_subset_union euclideanOutside_isOpen euclideanInside_isOpen
    euclideanInside_disjoint_outside.symm cov ⟨p,hpK,hp⟩
  apply Subset.antisymm inside
  intro y hy
  by_contra hm
  exact (euclideanOutside_eq_compl.subset (out hm)) hy

theorem hits_iff_tile {a : E} {s : ℕ → Stage {a} univ} {𝓑 : Set (Set E)}
    (hb : IsTopologicalBasis 𝓑) (H : E ≃ₜ E)
    (solid : H '' closedBall (0:E) 1 = closure (⋃ n, (s n).carrier))
    (sub : H '' closedBall (0:E) 1 ⊆ euclideanTile) :
    HitsAll 𝓑 s ↔ H '' closedBall (0:E) 1 = euclideanTile := by
  constructor
  · intro hit
    have U : euclideanInside ⊆ closure (⋃ n, (s n).carrier) := by
      intro x hx
      apply _root_.mem_closure_iff.mpr
      intro V hV hxin
      obtain ⟨O,hO,hxO,hos⟩ := hb.exists_subset_of_mem_open hxin hV
      obtain ⟨n,z,hz,kz⟩ := hit O hO ⟨x,hxO,hx⟩
      exact ⟨z,hos hz,mem_iUnion.mpr ⟨n,kz⟩⟩
    apply Subset.antisymm sub
    rw [solid,← closureInside]
    exact closure_minimal U isClosed_closure
  · intro eq O hO hU
    obtain ⟨y,hyO,hyU⟩ := hU
    have hy : y ∈ closure (⋃ n, (s n).carrier) := by
      rw [← solid,eq]
      exact interior_subset (euclideanInside_eq_interior ▸ hyU)
    obtain ⟨z,hz,hu⟩ := _root_.mem_closure_iff.mp hy O (hb.isOpen hO) hyO
    obtain ⟨n,hn⟩ := mem_iUnion.mp hu
    exact ⟨n,z,hz,hn⟩

theorem mesh_iff_hits {a : E} {s : ℕ → Stage {a} univ} {𝓑 : Set (Set E)} (hb : IsTopologicalBasis 𝓑)
    (Q : ℕ → Finset E) (μ : ℕ → ℝ) (hμ : Tendsto μ atTop (𝓝 0)) (hQ : ∀ n, (Q n : Set E) ⊆ range e)
    (cover : ∀ n, ∀ x ∈ range e, ∃ q ∈ Q n, dist x q < μ n)
    (H : E ≃ₜ E) (hF : TendstoUniformly (fun n => (s n).chart) H atTop)
    (solid : H '' closedBall (0:E) 1 = closure (⋃ n, (s n).carrier))
    (sub : H '' closedBall (0:E) 1 ⊆ euclideanTile) : MeshTest Q μ s ↔ HitsAll 𝓑 s := by
  rw [hits_iff_tile hb H solid sub]
  constructor
  · intro good
    apply tile_of_boundary_covered H sub
    intro x hx
    rw [solid]
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨n,hn,hbnd⟩ := good (ε/2) (half_pos hε)
    obtain ⟨q,hq,hxq⟩ := cover n x hx
    have ne : (s (n+1)).carrier.Nonempty := ⟨a,interior_subset ((s (n+1)).core (mem_singleton a))⟩
    obtain ⟨z,hz,hqz⟩ := (infDist_lt_iff ne).mp (hbnd q hq)
    exact ⟨z,mem_iUnion.mpr ⟨n+1,hz⟩,(dist_triangle x q z).trans_lt (by linarith)⟩
  · intro eq ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hF ε hε)
    obtain ⟨M,hM⟩ := eventually_atTop.mp (hμ.eventually (gt_mem_nhds hε))
    let n := max N M
    refine ⟨n,hM n (le_max_right ..),?_⟩
    intro q hq
    have hQT : q ∈ euclideanTile := euclideanTile_isClosed.frontier_subset
      (boundaryEmbedding_range_eq_frontier.subset (hQ n hq))
    obtain ⟨z,hz,rfl⟩ := eq.symm.subset hQT
    exact (infDist_le_dist_of_mem ((chart_solid (s (n+1))).subset (mem_image_of_mem _ hz))).trans_lt
      (hN (n+1) ((le_max_left ..).trans (Nat.le_succ n)) z)

/-- Once the finite test holds, the actual limiting chart gives all four
original images with one ambient map. -/
theorem original_four_images {a : E} {s : ℕ → Stage {a} univ} {𝓑 : Set (Set E)}
    (hb : IsTopologicalBasis 𝓑) (H : E ≃ₜ E)
    (solid : H '' closedBall (0:E) 1 = closure (⋃ n, (s n).carrier))
    (sub : H '' closedBall (0:E) 1 ⊆ euclideanTile) (hit : HitsAll 𝓑 s) :
    let Φ := planeEuclideanHomeomorph.trans H.symm
    Φ '' closure (range projectedPrefix) = closedBall (0:E) 1 ∧
      Φ '' frontier (closure (range projectedPrefix)) = sphere (0:E) 1 ∧
      Φ '' interior (closure (range projectedPrefix)) = ball (0:E) 1 ∧
      Φ '' (closure (range projectedPrefix))ᶜ = (closedBall (0:E) 1)ᶜ := by
  have hd := (hits_iff_tile hb H solid sub).mp hit
  have surf : H '' sphere (0:E) 1 = range e := by
    calc
      H '' sphere (0:E) 1 = H '' frontier (closedBall (0:E) 1) :=
        congrArg (fun S : Set E => H '' S) (frontier_closedBall (0:E) one_ne_zero).symm
      _ = frontier (H '' closedBall (0:E) 1) := H.image_frontier _
      _ = range e := (congrArg frontier hd).trans boundaryEmbedding_range_eq_frontier.symm
  have rev : H.symm '' range e = sphere (0:E) 1 := by rw [← surf,H.image_symm,H.preimage_image]
  let Φ := planeEuclideanHomeomorph.trans H.symm
  have fr : Φ '' frontier (planeTranslate 0) = sphere (0:E) 1 := by
    change (H.symm ∘ planeEuclideanHomeomorph) '' frontier (planeTranslate 0) = _
    rw [Set.image_comp]
    rw [boundaryEmbedding_range] at rev
    exact rev
  rw [closure_projectedPrefixes_eq_planeTile]
  exact ⟨OriginalBallSide.same_map_original_body Φ fr,fr,OriginalBallSide.same_map_original_interior Φ fr,
    OriginalBallSide.same_map_original_exterior Φ fr⟩

/-- The limit preimage witnesses both tail requirements simultaneously
for every stage, including at the original boundary itself. -/
theorem common_label_at_every_tail {a : E} {s : ℕ → Stage {a} univ} {𝓑 : Set (Set E)}
    (hb : IsTopologicalBasis 𝓑) (H : E ≃ₜ E)
    (solid : H '' closedBall (0:E) 1 = closure (⋃ n, (s n).carrier))
    (sub : H '' closedBall (0:E) 1 ⊆ euclideanTile) (hit : HitsAll 𝓑 s)
    {α β : ℕ → ℝ} (fw : ∀ n x, dist ((s n).chart x) (H x) ≤ ∑' k, α (n+k))
    (inv : ∀ n y, dist ((s n).chart.symm y) (H.symm y) ≤ ∑' k, β (n+k)) :
    ∀ y ∈ euclideanTile, ∃ z ∈ closedBall (0:E) 1, H z = y ∧
      ∀ n, dist y ((s n).chart z) ≤ ∑' k, α (n+k) ∧ dist ((s n).chart.symm y) z ≤ ∑' k, β (n+k) := by
  intro y hy
  obtain ⟨z,hz,rfl⟩ := ((hits_iff_tile hb H solid sub).mp hit).symm.subset hy
  exact ⟨z,hz,rfl,fun n => ⟨(dist_comm _ _).trans_le (fw n z),by simpa only [H.symm_apply_apply] using inv n (H z)⟩⟩

end RauzyN4.BingOuterMeshCriterion
