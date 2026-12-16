import RauzyN4.FrozenOriginalBoundaryFarDiskGoal

noncomputable section
open Set Topology
open scoped ContinuousMap
namespace RauzyN4.OriginalBoundaryPuncturedCoordinates
open R148ActualEuclideanBoundarySphere
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

abbrev Plane2 := EuclideanSpace ℝ (Fin 2)

/-- The already proved sphere parameter, retaining the original ambient point. -/
def originalBoundaryParam : StandardSphere ≃ₜ euclideanBoundary :=
  boundaryEmbedding_isClosedEmbedding.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr boundaryEmbedding_range)

theorem originalBoundaryParam_val (x : StandardSphere) :
    (originalBoundaryParam x : Space3) = boundaryEmbedding x := rfl

def spherePuncturePlane (v : StandardSphere) :
    ({v}ᶜ : Set StandardSphere) ≃ₜ Plane2 := by
  letI : Fact (Module.finrank ℝ Space3 = 2 + 1) := ⟨by simp⟩
  exact (Homeomorph.setCongr (stereographic'_source (n := 2) v).symm).trans
    ((stereographic' 2 v).toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr (stereographic'_target (n := 2) v)).trans
        (Homeomorph.Set.univ _)))

/-- Intrinsic puncture of the WHOLE original boundary, not the ambient
complement and not either three-dimensional side. -/
def puncturedBoundaryPlane (p : euclideanBoundary) :
    ({p}ᶜ : Set euclideanBoundary) ≃ₜ Plane2 :=
  (originalBoundaryParam.symm.subtype (fun x => by
    simp only [mem_compl_iff, mem_singleton_iff, originalBoundaryParam.symm.injective.eq_iff])).trans
      (spherePuncturePlane (originalBoundaryParam.symm p))

def planeToOriginal (p : euclideanBoundary) : C(Plane2, Space3) :=
  ⟨fun z => ((puncturedBoundaryPlane p).symm z).val.val,
    continuous_subtype_val.comp (continuous_subtype_val.comp
      (puncturedBoundaryPlane p).symm.continuous)⟩

theorem planeToOriginal_embedding (p : euclideanBoundary) :
    IsEmbedding (planeToOriginal p) :=
  IsEmbedding.subtypeVal.comp (IsEmbedding.subtypeVal.comp
    (puncturedBoundaryPlane p).symm.isEmbedding)

theorem planeToOriginal_mem (p : euclideanBoundary) (z : Plane2) :
    planeToOriginal p z ∈ euclideanBoundary :=
  ((puncturedBoundaryPlane p).symm z).val.property

theorem planeToOriginal_ne (p : euclideanBoundary) (z : Plane2) :
    planeToOriginal p z ≠ p.val := by
  intro h
  exact ((puncturedBoundaryPlane p).symm z).property (Subtype.ext h)

theorem planeToOriginal_coordinates (p : euclideanBoundary)
    (x : ({p}ᶜ : Set euclideanBoundary)) :
    planeToOriginal p (puncturedBoundaryPlane p x) = x.val.val := by
  change ((puncturedBoundaryPlane p).symm (puncturedBoundaryPlane p x)).val.val = _
  rw [Homeomorph.symm_apply_apply]

end RauzyN4.OriginalBoundaryPuncturedCoordinates
