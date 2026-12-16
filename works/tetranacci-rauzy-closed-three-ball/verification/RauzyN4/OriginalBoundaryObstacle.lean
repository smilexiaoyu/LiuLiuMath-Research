import RauzyN4.FrozenBoundaryObstacleGoal
import RauzyN4.ConnectedOverlapShrinking

noncomputable section
open Set Topology Classical
namespace RauzyN4.OriginalBoundaryObstacle
open R148ActualEuclideanBoundarySphere OriginalBoundaryFarDisk BoundaryObstacleGoal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem original_obstacle : OriginalBoundaryObstacleGoal := by
  intro p hp s hs
  obtain ⟨r,hr,hrs,K,hK,hKr,hFK,R,hR,he,c,hH⟩ := original_far_disk p hp s hs
  letI : ContractibleSpace K := (contractible_iff_id_nullhomotopic K).mpr ⟨c,hH⟩
  let E : Set Space3 := (Metric.ball p s)ᶜ ∪ K
  have hKS : K ⊆ euclideanBoundary := fun _ hx => (hKr hx).1
  have hSK : euclideanBoundary ∩ E = K := by
    ext x
    constructor
    · rintro ⟨hx,hout | hk⟩
      · exact hFK ⟨hx,hout⟩
      · exact hk
    · intro hx
      exact ⟨hKS hx,Or.inr hx⟩
  have hUnion : euclideanBoundary ∪ E = euclideanBoundary ∪ (Metric.ball p s)ᶜ := by
    ext x
    constructor
    · rintro (hx | hx | hx)
      · exact Or.inl hx
      · exact Or.inr hx
      · exact Or.inl (hKS hx)
    · rintro (hx | hx)
      · exact Or.inl hx
      · exact Or.inr (Or.inl hx)
  have hEr : E ⊆ (Metric.ball p r)ᶜ := by
    rintro x (hx | hx)
    · exact fun hrx => hx (Metric.ball_subset_ball hrs hrx)
    · exact (hKr hx).2
  have hE : IsClosed E := Metric.isOpen_ball.isClosed_compl.union hK.isClosed
  have hconn : IsPathConnected (euclideanBoundary ∩ E) := by
    rw [hSK]
    exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  refine ⟨r,hr,hrs,K,E,hK,inferInstance,hE,hSK,hUnion,subset_union_left,hEr,?_⟩
  intro U V hU hV hSU hEV
  exact ConnectedOverlapShrinking.reducedH0_shrink euclideanBoundary_isClosed hE hconn
    U V hU hV hSU hEV

theorem original_frozen_goal : OriginalBoundaryObstacleGoal := original_obstacle

end RauzyN4.OriginalBoundaryObstacle
