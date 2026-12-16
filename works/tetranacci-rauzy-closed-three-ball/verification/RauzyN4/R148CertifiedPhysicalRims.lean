import RauzyN4.R148RegisteredParentFrontier
import RauzyN4.BingBothStagePhysicalFaceRims

noncomputable section
open Set DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.R148CertifiedPhysicalRims
open BingActualCubicalCells BingBothStageFaceEdgeData BingBothStagePhysicalFaceRims
open R148CompleteMacroContexts R148RegisteredParentFrontier
set_option autoImplicit false

theorem parent_frontier (s : Stage) (c : Context) :
    frontier (physicalParent s c) = ⋃ f : FacesIn c, physicalFace s f.val := by
  fin_cases s
  · exact physical_registered_frontier false c
  · exact physical_registered_frontier true c

theorem actual_rim (s : Stage) (c : Context) (f : FacesIn c) {q : (Fin 3 → ℝ) → E3}
    (hq : IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) (physicalFace s f.val)) :
    q '' stdSimplexBoundary 2 = physicalRim s f.val :=
  image_boundary_eq_registered_rim s c (parent_frontier s c) f hq

theorem actual_face_cell (s : Stage) (c : Context) (f : FacesIn c) :
    IsPLCellOn 2 (physicalFace s f.val) (physicalRim s f.val) :=
  physicalFace_isPLCellOn s c (parent_frontier s c) f

end RauzyN4.R148CertifiedPhysicalRims
