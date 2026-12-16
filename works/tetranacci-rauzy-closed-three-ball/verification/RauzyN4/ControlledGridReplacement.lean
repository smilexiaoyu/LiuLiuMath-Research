import RauzyN4.FrozenControlledGridGoal
import RauzyN4.ControlledEdgeReplacement
import DifferentialGeometry.Topology.VanKampen.CoveredPath

noncomputable section
open Set Topology Classical Metric
open scoped ContinuousMap
namespace RauzyN4.ControlledGridReplacement
open DifferentialGeometry.Topology.VanKampen
open ControlledGridGoal ControlledEdgeGoal ControlledEdgeReplacement
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem boundary_position {n : ℕ} (hn : 0 < n) (v : Vertices n)
    (hv : v ∈ boundaryVertices n) : OnBoundary (position v) := by
  rcases hv with h | h | h | h
  · exact Or.inl (by simp [position, h])
  · exact Or.inr (Or.inl (by simp [position, h, standardTime_last hn]))
  · exact Or.inr (Or.inr (Or.inl (by simp [position, h])))
  · exact Or.inr (Or.inr (Or.inr (by simp [position, h, standardTime_last hn])))

theorem boundary_edge_endpoints {n : ℕ} (e : Edges n) (he : e ∈ boundaryEdges n) :
    edgeSource e ∈ boundaryVertices n ∧ edgeTarget e ∈ boundaryVertices n := by
  rcases e with ⟨i,j⟩ | ⟨i,j⟩
  · change j = 0 ∨ j = Fin.last n at he
    rcases he with rfl | rfl <;> simp [edgeSource, edgeTarget, boundaryVertices]
  · change i = 0 ∨ i = Fin.last n at he
    rcases he with rfl | rfl <;> simp [edgeSource, edgeTarget, boundaryVertices]

theorem boundary_edge_parameter {n : ℕ} (hn : 0 < n) (e : Edges n)
    (he : e ∈ boundaryEdges n) (τ : unitInterval) : OnBoundary (parameterEdge e τ) := by
  rcases e with ⟨i,j⟩ | ⟨i,j⟩
  · change j = 0 ∨ j = Fin.last n at he
    rcases he with rfl | rfl <;> simp [parameterEdge, OnBoundary, standardTime_last hn]
  · change i = 0 ∨ i = Fin.last n at he
    rcases he with rfl | rfl <;> simp [parameterEdge, OnBoundary, standardTime_last hn]

theorem parameterEdge_near_source {n : ℕ} (hn : 0 < n) (e : Edges n) (τ : unitInterval) :
    dist (parameterEdge e τ) (position (edgeSource e)) ≤ 1 / (n : ℝ) := by
  rcases e with ⟨i,j⟩ | ⟨i,j⟩
  · change max (dist (Set.Icc.convexComb (standardTime n i.castSucc)
        (standardTime n i.succ) τ) (standardTime n i.castSucc))
        (dist (standardTime n j) (standardTime n j)) ≤ _
    rw [dist_self, max_eq_left dist_nonneg, dist_comm]
    exact Path.dist_standardTime_le hn i _
      ⟨Set.Icc.le_convexComb (standardTime_castSucc_le_succ hn i) τ,
        Set.Icc.convexComb_le (standardTime_castSucc_le_succ hn i) τ⟩
  · change max (dist (standardTime n i) (standardTime n i))
        (dist (Set.Icc.convexComb (standardTime n j.castSucc)
          (standardTime n j.succ) τ) (standardTime n j.castSucc)) ≤ _
    rw [dist_self, max_eq_right dist_nonneg, dist_comm]
    exact Path.dist_standardTime_le hn j _
      ⟨Set.Icc.le_convexComb (standardTime_castSucc_le_succ hn j) τ,
        Set.Icc.convexComb_le (standardTime_castSucc_le_succ hn j) τ⟩

theorem cell_near_corner {n : ℕ} (hn : 0 < n) (i j : Fin n)
    (z : ParameterSquare) (hz : z ∈ cell n i j) :
    dist z (position (i.castSucc,j.castSucc)) ≤ 1 / (n : ℝ) := by
  change max (dist z.1 (standardTime n i.castSucc))
    (dist z.2 (standardTime n j.castSucc)) ≤ _
  exact max_le
    (by simpa only [dist_comm] using Path.dist_standardTime_le hn i z.1 hz.1)
    (by simpa only [dist_comm] using Path.dist_standardTime_le hn j z.2 hz.2)

/-- The mesh and EVERY actual open-side edge are constructed from the
original square map. No finite grid is a caller input. -/
theorem original_controlled_grid : OriginalControlledGridGoal := by
  intro inside O hO D hboundary ε hε
  let D0 := ambientSquare inside O D
  have hC : IsCompact (Set.range D0) := isCompact_range D0.continuous
  have hCO : Set.range D0 ⊆ closedSide inside ∩ O := by
    rintro _ ⟨z, rfl⟩
    exact (D z).property
  obtain ⟨η, hη, hrepl⟩ := original_controlled_edges inside O hO
    (Set.range D0) hC hCO ε hε
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous D0.continuous) (min η ε) (lt_min hη hε)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (K := ℝ) hδ
  let n := m + 1
  have hn : 0 < n := Nat.succ_pos m
  have hmesh : 1 / (n : ℝ) < δ := by simpa [n] using hm
  refine ⟨n, hn, ?_, ?_⟩
  · intro i j z hz
    exact (hunif ((cell_near_corner hn i j z hz).trans_lt hmesh)).trans_le (min_le_right η ε)
  · apply hrepl (Vertices n) (Edges n) (fun v => D0 (position v))
      (fun v => Set.mem_range_self (position v)) edgeSource edgeTarget
      (fun e => (parameterEdge e).map D0.continuous)
    · intro e τ
      exact (hunif ((parameterEdge_near_source hn e τ).trans_lt hmesh)).trans_le (min_le_left η ε)
    · intro v hv
      exact ⟨hboundary _ (boundary_position hn v hv), (D (position v)).property.2⟩
    · exact boundary_edge_endpoints
    · intro e he τ
      exact ⟨hboundary _ (boundary_edge_parameter hn e he τ), (D (parameterEdge e τ)).property.2⟩

theorem original_frozen_goal : OriginalControlledGridGoal := original_controlled_grid

end RauzyN4.ControlledGridReplacement
