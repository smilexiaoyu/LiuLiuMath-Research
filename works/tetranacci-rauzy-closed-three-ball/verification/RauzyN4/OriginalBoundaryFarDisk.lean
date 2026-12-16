import RauzyN4.OriginalBoundaryPuncturedCoordinates

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
namespace RauzyN4.OriginalBoundaryFarDisk
open R148ActualEuclideanBoundarySphere OriginalBoundaryPuncturedCoordinates BoundaryFarDiskGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- This construction uses only the accepted INTRINSIC sphere recognition.
The compact disk is an actual subset of the ORIGINAL fractal boundary. -/
theorem original_far_disk : OriginalBoundaryFarDiskGoal := by
  intro p hp s hs
  let pS : euclideanBoundary := ⟨p,hp⟩
  let F : Set Space3 := euclideanBoundary \ Metric.ball p s
  have hF : IsCompact F := euclideanBoundary_isCompact.diff Metric.isOpen_ball
  letI : CompactSpace F := isCompact_iff_compactSpace.mp hF
  let toPuncture : C(F, ({pS}ᶜ : Set euclideanBoundary)) :=
    ⟨fun x => ⟨⟨x.val,x.property.1⟩,by
      intro he
      have hxp : x.val = p := congrArg Subtype.val he
      exact x.property.2 (hxp ▸ Metric.mem_ball_self hs)⟩,
      by fun_prop⟩
  let chart : C(F, Plane2) :=
    (⟨puncturedBoundaryPlane pS,(puncturedBoundaryPlane pS).continuous⟩ : C(_,Plane2)).comp toPuncture
  obtain ⟨R,hR,hRbound⟩ := (isCompact_range chart.continuous).isBounded.subset_closedBall_lt 0 (0 : Plane2)
  let K : Set Space3 := Set.image (planeToOriginal pS) (Metric.closedBall (0 : Plane2) R)
  have hK : IsCompact K := (isCompact_closedBall (0 : Plane2) R).image (planeToOriginal pS).continuous
  have hKS : K ⊆ euclideanBoundary := by
    rintro _ ⟨z,hz,rfl⟩
    exact planeToOriginal_mem pS z
  have hpK : p ∉ K := by
    rintro ⟨z,hz,he⟩
    exact planeToOriginal_ne pS z he
  obtain ⟨t,ht,htK⟩ := Metric.isOpen_iff.mp hK.isClosed.isOpen_compl p hpK
  let r := min t s
  have hr : 0 < r := lt_min ht hs
  have hKr : K ⊆ euclideanBoundary \ Metric.ball p r := by
    intro x hx
    exact ⟨hKS hx,fun hxb => htK (Metric.ball_subset_ball (min_le_left t s) hxb) hx⟩
  have hFK : F ⊆ K := by
    intro x hx
    refine ⟨chart ⟨x,hx⟩,hRbound (Set.mem_range_self _),?_⟩
    exact planeToOriginal_coordinates pS (toPuncture ⟨x,hx⟩)
  let e : K ≃ₜ (Metric.closedBall (0 : Plane2) R) :=
    ((planeToOriginal_embedding pS).homeomorphImage (Metric.closedBall (0 : Plane2) R)).symm
  letI : ContractibleSpace (Metric.closedBall (0 : Plane2) R) :=
    (convex_closedBall (0 : Plane2) R).contractibleSpace
      ⟨0,Metric.mem_closedBall_self hR.le⟩
  letI : ContractibleSpace K := e.contractibleSpace
  obtain ⟨c,⟨H⟩⟩ := id_nullhomotopic K
  exact ⟨r,hr,min_le_right t s,K,hK,hKr,hFK,R,hR,⟨e⟩,c,⟨H⟩⟩

theorem original_frozen_goal : OriginalBoundaryFarDiskGoal := original_far_disk

end RauzyN4.OriginalBoundaryFarDisk
