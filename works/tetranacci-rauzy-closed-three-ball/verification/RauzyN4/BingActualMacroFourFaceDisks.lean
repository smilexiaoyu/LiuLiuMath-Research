import RauzyN4.BingCubicalExtendedFaceModels
import RauzyN4.BingMacroFourFaceCarriers
import RauzyN4.BingActualMacroFaceDisks

/-! Actual complete macro-four faces are PL disks, with no external
geometric or finite-table hypothesis. Together with macro-three this pays
both stages of every registered two-dimensional boundary face. -/
noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.BingActualMacroFourFaceDisks
open BingActualCubicalCells BingSignedCubicalCellImages BingCubicalExtendedFaceModels
open R148CubicalCellSemantics R148LiteralMacroVertexOracle R148SteppedSurfaceProjection
open R148WholeMacroFaces (FaceId faceState)
open BingMacroFourFaceCarriers
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

structure FaceModelData where
  model : Fin 9
  perm : Fin 9
  sign : Fin 4
  offset : Z4

def permutations : Fin 9 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3],
    ![0, 2, 1, 3],
    ![0, 2, 3, 1],
    ![0, 3, 1, 2],
    ![2, 0, 1, 3],
    ![2, 0, 3, 1],
    ![2, 3, 0, 1],
    ![3, 0, 1, 2],
    ![3, 1, 2, 0]]

def signFlags : Fin 4 → Fin 4 → Bool :=
  ![![true, true, true, true],
    ![true, true, false, false],
    ![true, false, false, true],
    ![true, false, false, false]]

def faceData : FaceId → FaceModelData :=
  ![⟨3, 7, 0, ![0, 1, 2, 1]⟩,
    ⟨0, 4, 0, ![0, 2, 0, 2]⟩,
    ⟨6, 7, 3, ![0, 1, 0, 1]⟩,
    ⟨0, 0, 0, ![1, 1, 2, -1]⟩,
    ⟨2, 4, 2, ![1, 1, 1, -1]⟩,
    ⟨1, 5, 0, ![0, 1, 2, 1]⟩,
    ⟨5, 7, 2, ![0, 1, 1, 1]⟩,
    ⟨1, 2, 0, ![1, 2, -1, 2]⟩,
    ⟨3, 3, 0, ![1, 2, 1, -1]⟩,
    ⟨4, 6, 0, ![0, 2, 1, 1]⟩,
    ⟨4, 6, 0, ![1, 0, 2, 1]⟩,
    ⟨3, 3, 0, ![1, 0, 2, 1]⟩,
    ⟨1, 2, 0, ![1, 0, 2, 1]⟩,
    ⟨7, 8, 0, ![1, 2, -1, 2]⟩,
    ⟨3, 0, 0, ![1, 2, -1, 2]⟩,
    ⟨8, 7, 0, ![1, 2, 1, -1]⟩,
    ⟨4, 6, 0, ![1, 0, 2, 1]⟩,
    ⟨5, 7, 0, ![1, 1, 0, 2]⟩,
    ⟨6, 7, 0, ![1, 1, 1, 0]⟩,
    ⟨8, 7, 0, ![0, 2, 1, 1]⟩,
    ⟨3, 3, 0, ![1, 0, 2, 1]⟩,
    ⟨2, 4, 0, ![1, 1, 0, 2]⟩,
    ⟨3, 0, 0, ![1, 2, 1, -1]⟩,
    ⟨0, 4, 0, ![1, 1, 2, -1]⟩,
    ⟨7, 8, 0, ![0, 2, 1, 1]⟩,
    ⟨1, 2, 0, ![1, 0, 2, 1]⟩,
    ⟨1, 2, 0, ![1, 2, -1, 2]⟩,
    ⟨1, 5, 0, ![1, 2, -1, 2]⟩,
    ⟨0, 0, 0, ![1, 2, -1, 2]⟩,
    ⟨3, 3, 0, ![1, 2, 1, -1]⟩,
    ⟨3, 7, 0, ![1, 2, 1, -1]⟩,
    ⟨4, 6, 0, ![0, 2, 1, 1]⟩,
    ⟨3, 7, 0, ![1, 0, 2, 1]⟩,
    ⟨0, 1, 0, ![2, -1, 1, 2]⟩,
    ⟨2, 6, 1, ![2, -1, 1, 1]⟩,
    ⟨0, 0, 0, ![2, 0, 2, -1]⟩,
    ⟨1, 5, 0, ![1, 0, 2, 1]⟩,
    ⟨1, 2, 0, ![2, -1, 2, 1]⟩,
    ⟨1, 2, 0, ![2, 0, 0, 2]⟩,
    ⟨1, 5, 0, ![2, 0, 0, 2]⟩,
    ⟨0, 0, 0, ![2, 0, 0, 2]⟩,
    ⟨3, 3, 0, ![2, 0, 2, -1]⟩,
    ⟨3, 7, 0, ![2, 0, 2, -1]⟩,
    ⟨4, 6, 0, ![1, 0, 2, 1]⟩,
    ⟨1, 2, 0, ![2, 0, 0, 2]⟩,
    ⟨2, 6, 0, ![2, 0, 1, 0]⟩,
    ⟨3, 7, 0, ![1, 0, 2, 1]⟩,
    ⟨0, 0, 0, ![2, 0, 2, -1]⟩,
    ⟨0, 1, 0, ![2, 0, 2, -1]⟩,
    ⟨1, 5, 0, ![1, 0, 2, 1]⟩,
    ⟨4, 6, 0, ![2, -1, 2, 1]⟩,
    ⟨3, 3, 0, ![2, -1, 2, 1]⟩,
    ⟨1, 2, 0, ![2, -1, 2, 1]⟩,
    ⟨1, 5, 0, ![2, 0, 0, 2]⟩,
    ⟨0, 0, 0, ![2, 0, 0, 2]⟩,
    ⟨3, 7, 0, ![2, 0, 2, -1]⟩,
    ⟨0, 4, 0, ![1, 1, 0, 2]⟩,
    ⟨0, 1, 0, ![2, 0, 0, 2]⟩,
    ⟨0, 0, 0, ![2, 1, -1, 2]⟩,
    ⟨2, 4, 0, ![2, 1, 0, 0]⟩,
    ⟨0, 4, 0, ![2, 1, 0, 0]⟩,
    ⟨5, 7, 0, ![1, 1, 0, 2]⟩,
    ⟨1, 2, 0, ![2, 0, 0, 2]⟩,
    ⟨0, 0, 0, ![2, 1, 0, 0]⟩,
    ⟨0, 4, 0, ![1, 1, 0, 2]⟩,
    ⟨1, 2, 0, ![2, 1, -1, 2]⟩,
    ⟨0, 1, 0, ![2, 1, 0, 0]⟩,
    ⟨5, 7, 2, ![2, 0, -1, 2]⟩,
    ⟨2, 4, 2, ![2, 0, -1, 2]⟩,
    ⟨0, 4, 0, ![2, 1, 0, 0]⟩,
    ⟨6, 7, 0, ![1, 1, 1, 0]⟩,
    ⟨2, 6, 0, ![2, 0, 1, 0]⟩,
    ⟨0, 0, 0, ![2, 1, 0, 0]⟩,
    ⟨0, 0, 0, ![2, 1, 1, -1]⟩,
    ⟨2, 6, 1, ![2, 1, 0, -1]⟩,
    ⟨6, 7, 3, ![2, 0, 0, -1]⟩]

theorem permutations_bijective (p : Fin 9) : Function.Bijective (permutations p) := by
  fin_cases p <;> decide

def coordinatePerm (f : FaceId) : Fin 4 ≃ Fin 4 :=
  Equiv.ofBijective (permutations (faceData f).perm) (permutations_bijective _)

theorem literal_face_binding (f : FaceId) :
    (faceSquares f).toFinset = (extendedCodes (faceData f).model).image
      (mapCode (faceData f).offset (coordinatePerm f) (signFlags (faceData f).sign)) := by
  fin_cases f <;> decide

theorem whole_face_isPLBall (f : FaceId) : IsPLBall 2 (pairBody f) := by
  have he : pairBody f = cellUnion (faceSquares f).toFinset := by
    rw [whole_face_eq_squares]
    ext x
    simp [cellUnion]
  rw [he,literal_face_binding]
  exact isPLBall_signed_cellUnion (extended_isPLBall (faceData f).model)
    (faceData f).offset (coordinatePerm f) (signFlags (faceData f).sign)

theorem projected_whole_face_isPLBall (f : FaceId) :
    IsPLBall 2 (physicalProjection '' pairBody f) := by
  have hF := whole_face_isPLBall f
  have hsub : pairBody f ⊆ surface := by
    intro x hx
    exact macroCarrier_subset_surface (valid_zero (faceState f).1) 4 hx.1
  have hinj : InjOn physicalProjection (pairBody f) := physicalProjection_injOn_surface.mono hsub
  have hg : IsPiecewiseAffineOn physicalProjection (univ : Set R4) :=
    isPiecewiseAffineOn_of_affine physicalProjection.toAffineMap isOpen_univ
  have hl := hg.mono_of_isPolyhedron hF.isPolyhedron (subset_univ (pairBody f))
  exact hF.of_isPLHomeomorphOn
    (isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hF.isPolyhedron hl hinj.bijOn_image)

/-- Literal all-type statement at both stages; each of the 448 registered
context occurrences at either stage is one of these complete faces. -/
theorem both_stages_isPLBall (s : Fin 2) (f : FaceId) :
    IsPLBall 2 (macroCarrier (0,(faceState f).1) (3+s.val) ∩
      macroCarrier (Coloured.Kernel.carryVector (faceState f).2.1,(faceState f).2.2) (3+s.val)) := by
  fin_cases s
  · exact BingActualMacroFaceDisks.whole_face_isPLBall f
  · exact whole_face_isPLBall f

theorem both_stages_projected_isPLBall (s : Fin 2) (f : FaceId) :
    IsPLBall 2 (physicalProjection '' (macroCarrier (0,(faceState f).1) (3+s.val) ∩
      macroCarrier (Coloured.Kernel.carryVector (faceState f).2.1,(faceState f).2.2) (3+s.val))) := by
  fin_cases s
  · exact BingActualMacroFaceDisks.projected_whole_face_isPLBall f
  · exact projected_whole_face_isPLBall f

end RauzyN4.BingActualMacroFourFaceDisks
