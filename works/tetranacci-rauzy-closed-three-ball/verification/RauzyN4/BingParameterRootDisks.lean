import RauzyN4.R148OriginalRootCellDisks
import RauzyN4.R148ActualEuclideanBoundarySphere
import RauzyN4.OriginalBoundaryRootIntersections
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Convex.Contractible

noncomputable section
open Set Metric Topology
namespace RauzyN4.BingParameterRootDisks
open R148ActualEuclideanBoundarySphere
abbrev P2 := EuclideanSpace ℝ (Fin 2)
abbrev S2 := StandardSphere
abbrev D2 := ↥(closedBall (0 : P2) 1)
private abbrev e := R148BoundarySphereGluing.boundarySphereHomeomorph
def rootDisk (r : Fin 12) : Set S2 := e '' boundaryFace r
def rootDiskChart (r : Fin 12) : D2 ≃ₜ ↥(rootDisk r) :=
  (R148OriginalRootCellDisks.rootClosedDiskHomeomorph r).trans
    ((rootBoundaryFaceHomeomorph r).trans (e.image (boundaryFace r)))
theorem rootDisk_closed (r : Fin 12) : IsClosed (rootDisk r) :=
  e.isClosedMap _ (boundaryFace_isClosed r)
theorem rootDisk_cover (q : S2) : ∃ r, q ∈ rootDisk r := by
  obtain ⟨r,hr⟩ := boundaryFace_cover (e.symm q)
  exact ⟨r,e.symm q,hr,e.apply_symm_apply q⟩
instance rootDisk_tietze (r : Fin 12) : TietzeExtension.{0,0} ↥(rootDisk r) := by
  let : TietzeExtension.{0,0} D2 := Metric.instTietzeExtensionClosedBall ℝ _ (by norm_num : (0:ℝ)<1)
  exact TietzeExtension.of_homeo (rootDiskChart r).symm
instance rootDisk_contractible (r : Fin 12) : ContractibleSpace ↥(rootDisk r) := by
  let : ContractibleSpace D2 := (convex_closedBall (0 : P2) 1).contractibleSpace
    ⟨0,mem_closedBall_self (by norm_num)⟩
  exact (rootDiskChart r).symm.contractibleSpace
def rootEdge (r : Fin 12) (k : Fin 4) : Set S2 :=
  e '' (boundaryVal ⁻¹' perimeterPiece r k)
def rootEdgeChart (r : Fin 12) (k : Fin 4) : ReversingZipper.Interval ≃ₜ ↥(rootEdge r k) := by
  have hr : perimeterPiece r k ⊆ range boundaryVal := by
    intro x hx
    have hp : x ∈ rootPerimeter r := mem_iUnion.mpr ⟨k,hx⟩
    exact ⟨liftRootPoint r x (rootPerimeter_subset_root r hp),rfl⟩
  exact (perimeterHomeomorph r k).trans
    ((boundaryVal_embedding.homeomorphOfSubsetRange hr).symm.trans (e.image _))
theorem rootEdge_closed (r : Fin 12) (k : Fin 4) : IsClosed (rootEdge r k) := by
  let : CompactSpace ↥(rootEdge r k) := (rootEdgeChart r k).compactSpace
  exact (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace ↥(rootEdge r k))).isClosed
instance rootEdge_tietze (r : Fin 12) (k : Fin 4) : TietzeExtension.{0,0} ↥(rootEdge r k) := by
  let : TietzeExtension.{0,0} ReversingZipper.Interval := unitInterval.instTietzeExtension
  exact TietzeExtension.of_homeo (rootEdgeChart r k).symm
instance rootEdge_contractible (r : Fin 12) (k : Fin 4) : ContractibleSpace ↥(rootEdge r k) := by
  let : ContractibleSpace ReversingZipper.Interval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0,by simp⟩
  exact (rootEdgeChart r k).symm.contractibleSpace
theorem rootEdge_shared (r : Fin 12) (k : Fin 4) :
    ∃ j : Fin 12, j ≠ r ∧ ∃ l : Fin 4, rootEdge r k = rootEdge j l ∧
      rootEdge r k = rootDisk r ∩ rootDisk j := by
  obtain ⟨j,hj,hpair⟩ := perimeter_two_roots r k
  have hjmem : j ∈ rootArcFamily (perimeterArc r k) := by rw [hpair]; simp
  obtain ⟨l,hl⟩ := perimeter_covers_arcs j _ hjmem
  refine ⟨j,hj,l,?_,?_⟩
  · unfold rootEdge perimeterPiece
    rw [hl]
  · have hu : ({r,j} : Finset (Fin 12)).Nonempty := ⟨r,by simp⟩
    have pull : boundaryVal ⁻¹' rootJointSet {r,j} = boundaryFace r ∩ boundaryFace j := by
      rw [← BoundaryRootIntersections.boundaryVal_boundaryJoint_image hu,
        Set.preimage_image_eq _ boundaryVal_embedding.injective]
      ext x
      change (∀ i ∈ ({r,j} : Finset (Fin 12)), x ∈ boundaryFace i) ↔ _
      simp
    change e '' (boundaryVal ⁻¹' rootJointSet (rootArcFamily (perimeterArc r k))) =
      e '' boundaryFace r ∩ e '' boundaryFace j
    rw [hpair,pull,Set.image_inter e.injective]
open R148ActualSphereCompactification
theorem rootDisk_actual_image (r : Fin 12) :
    boundaryEmbedding '' rootDisk r =
      (fun x : BoundarySpace => planeEuclideanHomeomorph x.val) '' boundaryFace r := by
  have eval (x : BoundarySpace) : boundaryEmbedding (e x) = planeEuclideanHomeomorph x.val :=
    boundaryEmbedding_boundary_parameter x
  ext y
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,(eval x).symm⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨e x,⟨x,hx,rfl⟩,eval x⟩
end RauzyN4.BingParameterRootDisks
