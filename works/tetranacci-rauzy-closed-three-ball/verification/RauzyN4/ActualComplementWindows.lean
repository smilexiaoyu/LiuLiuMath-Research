import RauzyN4.IntegralDualityNaturalityCertified

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.ActualComplementWindows
open R148ActualEuclideanBoundarySphere R148ActualSphereCompactification
open IntegralComplementRestriction
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

/-- The original Euclidean chart into the original compactification. -/
def sphereChart : C(Space3, SphereThree) :=
  planeToSphere.comp ⟨planeEuclideanHomeomorph.symm,planeEuclideanHomeomorph.symm.continuous⟩

theorem sphereChart_openEmbedding : IsOpenEmbedding sphereChart :=
  planeToSphere_isOpenEmbedding.comp planeEuclideanHomeomorph.symm.isOpenEmbedding

theorem image_original_boundary : Set.image sphereChart euclideanBoundary = actualSphereBoundary := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨a,ha,rfl⟩ := hx
    refine ⟨⟨a,ha⟩,?_⟩
    change planeToSphere a = planeToSphere (planeEuclideanHomeomorph.symm (planeEuclideanHomeomorph a))
    rw [Homeomorph.symm_apply_apply]
  · rintro ⟨x,rfl⟩
    refine ⟨planeEuclideanHomeomorph x.val,⟨x.val,x.property,rfl⟩,?_⟩
    change planeToSphere (planeEuclideanHomeomorph.symm (planeEuclideanHomeomorph x.val)) = planeToSphere x.val
    rw [Homeomorph.symm_apply_apply]

def window (p : Space3) (r : ℝ) : Set Space3 := Metric.ball p r ∩ euclideanBoundaryᶜ

theorem window_open (p : Space3) (r : ℝ) : IsOpen (window p r) :=
  Metric.isOpen_ball.inter euclideanBoundary_isClosed.isOpen_compl

theorem window_mono (p : Space3) {r s : ℝ} (hrs : r ≤ s) : window p r ⊆ window p s :=
  fun _ hx => ⟨Metric.ball_subset_ball hrs hx.1,hx.2⟩

def windowInclusion (p : Space3) {r s : ℝ} (hrs : r ≤ s) : C(window p r,window p s) :=
  ContinuousMap.inclusion (window_mono p hrs)

def removed (p : Space3) (r : ℝ) : Set SphereThree := (Set.image sphereChart (window p r))ᶜ

theorem removed_closed (p : Space3) (r : ℝ) : IsClosed (removed p r) :=
  (sphereChart_openEmbedding.isOpenMap _ (window_open p r)).isClosed_compl

theorem removed_mono (p : Space3) {r s : ℝ} (hrs : r ≤ s) : removed p s ⊆ removed p r :=
  compl_subset_compl.mpr (image_mono (window_mono p hrs))

/-- The removed compactum is exactly the original sphere boundary together
with the exterior of the original charted ball, including infinity. -/
theorem removed_cover (p : Space3) (r : ℝ) :
    removed p r = actualSphereBoundary ∪ (Set.image sphereChart (Metric.ball p r))ᶜ := by
  have hi : Set.image sphereChart (window p r) =
      Set.image sphereChart (Metric.ball p r) \ Set.image sphereChart euclideanBoundary := by
    ext y
    constructor
    · rintro ⟨x,⟨hb,hn⟩,rfl⟩
      refine ⟨⟨x,hb,rfl⟩,?_⟩
      rintro ⟨z,hz,he⟩
      exact hn ((sphereChart_openEmbedding.injective he) ▸ hz)
    · rintro ⟨⟨x,hb,rfl⟩,hn⟩
      exact ⟨x,⟨hb,fun hx => hn ⟨x,hx,rfl⟩⟩,rfl⟩
  unfold removed
  rw [hi,image_original_boundary]
  ext x
  simp only [mem_compl_iff,mem_diff,mem_union]
  tauto

def windowEquiv (p : Space3) (r : ℝ) : window p r ≃ₜ ↥((removed p r)ᶜ) :=
  (sphereChart_openEmbedding.isEmbedding.homeomorphImage (window p r)).trans
    (Homeomorph.setCongr (compl_compl (Set.image sphereChart (window p r))).symm)

def windowMap (p : Space3) (r : ℝ) : C(window p r,↥((removed p r)ᶜ)) :=
  ⟨windowEquiv p r,(windowEquiv p r).continuous⟩

theorem windowMap_val (p : Space3) (r : ℝ) (x : window p r) :
    (windowMap p r x).val = sphereChart x.val := rfl

/-- The coordinate square keeps every original point and radius. -/
theorem window_square (p : Space3) {r s : ℝ} (hrs : r ≤ s) :
    (complementInclusion (removed_mono p hrs)).comp (windowMap p r) =
      (windowMap p s).comp (windowInclusion p hrs) := by
  ext x
  rfl

end RauzyN4.ActualComplementWindows
