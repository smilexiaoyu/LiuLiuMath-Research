import RauzyN4.StandardBallExteriorCohomology

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology
namespace RauzyN4.OriginalCompactifiedObstacle
open R148ActualEuclideanBoundarySphere R148ActualSphereCompactification
open ActualComplementWindows StandardBallExteriorCohomology
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000

/-- The original far disk produces an actual closed cover in the fixed
compactification. All intersection points and the original radii are retained. -/
theorem original_obstacle (p : Space3) (hp : p ∈ euclideanBoundary)
    (s : ℝ) (hs : 0 < s) :
    ∃ r : ℝ, 0 < r ∧ r ≤ s ∧ ∃ E : Set SphereThree,
      IsClosed E ∧ IsPathConnected (actualSphereBoundary ∩ E) ∧
      actualSphereBoundary ∪ E = removed p s ∧ E ⊆ exterior p r := by
  obtain ⟨r,hr,hrs,K,hK,hKr,hFK,R,hR,he,c,hH⟩ :=
    OriginalBoundaryFarDisk.original_far_disk p hp s hs
  letI : ContractibleSpace K := (contractible_iff_id_nullhomotopic K).mpr ⟨c,hH⟩
  have hKS : K ⊆ euclideanBoundary := fun _ hx => (hKr hx).1
  let L : Set SphereThree := sphereChart '' K
  let E : Set SphereThree := exterior p s ∪ L
  have hL : IsCompact L := hK.image sphereChart.continuous
  have hLS : L ⊆ actualSphereBoundary := by
    rw [← image_original_boundary]
    exact image_mono hKS
  have hInter : actualSphereBoundary ∩ E = L := by
    ext y
    constructor
    · rintro ⟨hy,hout | hL⟩
      · rw [← image_original_boundary] at hy
        obtain ⟨x,hx,rfl⟩ := hy
        have hxb : x ∉ Metric.ball p s := fun h => hout ⟨x,h,rfl⟩
        exact ⟨x,hFK ⟨hx,hxb⟩,rfl⟩
      · exact hL
    · intro hy
      exact ⟨hLS hy,Or.inr hy⟩
  have hUnion : actualSphereBoundary ∪ E = removed p s := by
    rw [removed_cover]
    ext y
    constructor
    · rintro (h | h | h)
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inl (hLS h)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  have hEr : E ⊆ exterior p r := by
    rintro y (hy | hy)
    · exact fun ⟨x,hx,heq⟩ => hy ⟨x,Metric.ball_subset_ball hrs hx,heq⟩
    · obtain ⟨x,hx,rfl⟩ := hy
      rintro ⟨z,hz,hzx⟩
      have heq : z = x := sphereChart_openEmbedding.injective hzx
      exact (hKr hx).2 (heq ▸ hz)
  refine ⟨r,hr,hrs,E,(exterior_closed p s).union hL.isClosed,?_,hUnion,hEr⟩
  rw [hInter]
  exact (isPathConnected_iff_pathConnectedSpace.mpr (inferInstance : PathConnectedSpace K)).image
    sphereChart.continuous

end RauzyN4.OriginalCompactifiedObstacle
