import RauzyN4.IntrinsicRootFaces
import RauzyN4.UniformRootPaths

/-! The already identified complete seam circles are now identified with the
ACTUAL relative frontiers of the roots in the entire original boundary. -/
noncomputable section
open Set Topology
namespace RauzyN4
set_option maxHeartbeats 3000000

theorem rootPerimeter_subset_root (r : Fin 12) : rootPerimeter r ⊆ rootContact r := by
  intro x hx
  rw [← fullRootSeam_eq_perimeter] at hx
  exact ⟨hx.1,hx.2.1⟩

def intrinsicFrontierMap (r : Fin 12) (t : Circle) : frontier (boundaryFace r) :=
  let y := rootPerimeterCircle r t
  let b := liftRootPoint r y (rootPerimeter_subset_root r y.property)
  ⟨b,(boundaryFace_frontier_iff r b).mpr y.property⟩

theorem intrinsicFrontierMap_continuous (r : Fin 12) : Continuous (intrinsicFrontierMap r) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact continuous_subtype_val.comp (rootPerimeterCircle r).continuous

theorem intrinsicFrontierMap_bijective (r : Fin 12) : Function.Bijective (intrinsicFrontierMap r) := by
  constructor
  · intro t u h
    have he := congrArg (fun x : frontier (boundaryFace r) => boundaryVal x.val) h
    exact (rootPerimeterCircle r).injective (Subtype.ext he)
  · intro x
    have hy := (boundaryFace_frontier_iff r x.val).mp x.property
    obtain ⟨t,ht⟩ := (rootPerimeterCircle r).surjective ⟨boundaryVal x.val,hy⟩
    refine ⟨t,?_⟩
    apply Subtype.ext
    apply boundaryVal_embedding.injective
    exact congrArg (fun y : rootPerimeter r => (y : R4)) ht

/-- Standard Circle to the root's genuine relative frontier in ∂K4. -/
def rootIntrinsicBoundaryCircle (r : Fin 12) : Circle ≃ₜ frontier (boundaryFace r) :=
  Equiv.toHomeomorphOfContinuousClosed
    (Equiv.ofBijective (intrinsicFrontierMap r) (intrinsicFrontierMap_bijective r))
    (intrinsicFrontierMap_continuous r) (intrinsicFrontierMap_continuous r).isClosedMap

def rootBoundaryFaceHomeomorph (r : Fin 12) : rootContact r ≃ₜ boundaryFace r where
  toFun x := ⟨liftRootPoint r x x.property,x.property⟩
  invFun x := ⟨boundaryVal x.val,x.property⟩
  left_inv x := rfl
  right_inv x := by apply Subtype.ext; apply Subtype.ext; rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val
  continuous_invFun := (boundaryVal_continuous.comp continuous_subtype_val).subtype_mk _

theorem boundaryFace_isCompact (r : Fin 12) : IsCompact (boundaryFace r) := by
  letI : CompactSpace (rootContact r) := isCompact_iff_compactSpace.mp (rootContact_isCompact r)
  have h : CompactSpace (boundaryFace r) := (rootBoundaryFaceHomeomorph r).compactSpace
  exact isCompact_iff_compactSpace.mpr h

theorem boundaryFace_locallyPathConnectedSpace (r : Fin 12) : LocallyPathConnectedSpace (boundaryFace r) := by
  letI := rootContact_locallyPathConnectedSpace r
  exact (rootBoundaryFaceHomeomorph r).isQuotientMap.locallyPathConnectedSpace

/-- A precise prerequisite package for R148, NOT a disk or sphere theorem. -/
theorem original_root_relative_topology : ∀ r : Fin 12,
    IsCompact (boundaryFace r) ∧
    closure (interior (boundaryFace r))=boundaryFace r ∧
    (interior (boundaryFace r)).Nonempty ∧
    LocallyPathConnectedSpace (boundaryFace r) ∧
    Nonempty (Circle ≃ₜ frontier (boundaryFace r)) :=
  fun r => ⟨boundaryFace_isCompact r,boundaryFace_regular_closed r,
    boundaryFace_interior_nonempty r,boundaryFace_locallyPathConnectedSpace r,
    ⟨rootIntrinsicBoundaryCircle r⟩⟩

end RauzyN4
