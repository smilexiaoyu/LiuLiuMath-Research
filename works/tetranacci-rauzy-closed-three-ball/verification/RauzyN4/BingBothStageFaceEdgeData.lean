import RauzyN4.BingMacroFourFaceCarriers
import RauzyN4.R148WholeMacroFaceBoundaries

/-! Checked whole-face edge incidences at both actual macro depths. Each
registered free edge belongs to another face in the same context, and every
coactive face-pair intersection is contained in the displayed free edges. -/
noncomputable section
namespace RauzyN4.BingBothStageFaceEdgeData
open Set Coloured R148SteppedSurfaceProjection R148LiteralMacroVertexOracle
open R148CubicalCellSemantics R148WholeMacroFaces R148CompleteMacroContexts
open R148FaceBoundaryWitnessData R148WholeMacroFaceBoundaries
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000

private theorem bool_and_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all

private theorem bool_or_true {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a <;> cases b <;> simp_all

abbrev Stage := Fin 2

def squaresAt (s : Stage) (f : FaceId) : List Z4 :=
  if s=0 then R148WholeMacroFaces.faceSquares f else BingMacroFourFaceCarriers.faceSquares f

def bodyAt (s : Stage) (f : FaceId) : Set R4 :=
  macroCarrier (0,(faceState f).1) (3+s.val) ∩
    macroCarrier (Kernel.carryVector (faceState f).2.1,(faceState f).2.2) (3+s.val)

theorem bodyAt_eq_squares (s : Stage) (f : FaceId) :
    bodyAt s f = ⋃ u ∈ squaresAt s f, closedCell u := by
  fin_cases s
  · exact whole_face_eq_squares f
  · exact BingMacroFourFaceCarriers.whole_face_eq_squares f

def fourEdges : FaceId → List Z4 :=
  ![[![0, 0, 1, 4], ![0, 0, 2, 3], ![0, 0, 3, 2], ![0, 1, 0, 4], ![0, 1, 4, 2], ![0, 2, 1, 4], ![0, 2, 2, 3], ![0, 2, 3, 2]],
    [![0, 2, -1, 4], ![0, 3, -2, 4], ![0, 3, 0, 4], ![0, 4, -1, 4]],
    [![0, 2, 1, 4], ![0, 2, 2, 3], ![0, 3, 0, 4], ![0, 3, 2, 2], ![0, 4, 0, 3], ![0, 4, 1, 2]],
    [![0, 1, 4, -2], ![1, 0, 4, -2], ![1, 2, 4, -2], ![2, 1, 4, -2]],
    [![0, 2, 3, -2], ![0, 3, 2, -2], ![1, 2, 4, -2], ![1, 4, 2, -2], ![2, 2, 3, -2], ![2, 3, 2, -2]],
    [![0, 0, 4, -1], ![0, 0, 4, 1], ![0, 1, 4, -2], ![0, 1, 4, 2], ![0, 2, 4, -1], ![0, 2, 4, 1]],
    [![0, 2, 3, -2], ![0, 2, 3, 2], ![0, 2, 4, -1], ![0, 2, 4, 1], ![0, 3, 2, -2], ![0, 3, 2, 2], ![0, 4, 2, -1], ![0, 4, 2, 1]],
    [![0, 4, -2, 1], ![0, 4, -2, 3], ![1, 4, -2, 0], ![1, 4, -2, 4], ![2, 4, -2, 1], ![2, 4, -2, 3]],
    [![0, 4, -1, 0], ![0, 4, 0, -1], ![0, 4, 1, -2], ![1, 4, -2, 0], ![1, 4, 2, -2], ![2, 4, -1, 0], ![2, 4, 0, -1], ![2, 4, 1, -2]],
    [![0, 4, -2, 1], ![0, 4, -2, 3], ![0, 4, -1, 0], ![0, 4, -1, 4], ![0, 4, 0, -1], ![0, 4, 0, 3], ![0, 4, 1, -2], ![0, 4, 1, 2], ![0, 4, 2, -1], ![0, 4, 2, 1]],
    [![2, 0, 0, 1], ![2, 0, 0, 3], ![2, 0, 1, 0], ![2, 0, 1, 4], ![2, 0, 2, -1], ![2, 0, 2, 3], ![2, 0, 3, -2], ![2, 0, 3, 2], ![2, 0, 4, -1], ![2, 0, 4, 1]],
    [![0, 0, 1, 4], ![0, 0, 2, 3], ![0, 0, 3, 2], ![1, 0, 0, 4], ![1, 0, 4, 2], ![2, 0, 1, 4], ![2, 0, 2, 3], ![2, 0, 3, 2]],
    [![0, 0, 4, -1], ![0, 0, 4, 1], ![1, 0, 4, -2], ![1, 0, 4, 2], ![2, 0, 4, -1], ![2, 0, 4, 1]],
    [![2, 0, 0, 1], ![2, 0, 0, 3], ![2, 1, 0, 0], ![2, 1, 0, 4], ![2, 2, -1, 0], ![2, 2, -1, 4], ![2, 3, -2, 0], ![2, 3, -2, 4], ![2, 4, -2, 1], ![2, 4, -2, 3]],
    [![0, 1, 0, 4], ![0, 2, -1, 4], ![0, 3, -2, 4], ![1, 0, 0, 4], ![1, 4, -2, 4], ![2, 1, 0, 4], ![2, 2, -1, 4], ![2, 3, -2, 4]],
    [![2, 0, 1, 0], ![2, 0, 2, -1], ![2, 0, 3, -2], ![2, 1, 0, 0], ![2, 1, 4, -2], ![2, 2, -1, 0], ![2, 2, 3, -2], ![2, 3, -2, 0], ![2, 3, 2, -2], ![2, 4, -1, 0], ![2, 4, 0, -1], ![2, 4, 1, -2]],
    [![2, 0, 0, 1], ![2, 0, 0, 3], ![2, 0, 1, 0], ![2, 0, 1, 4], ![2, 0, 2, -1], ![2, 0, 2, 3], ![2, 0, 3, -2], ![2, 0, 3, 2], ![2, 0, 4, -1], ![2, 0, 4, 1]],
    [![2, 0, 0, 1], ![2, 0, 0, 3], ![2, 1, 0, 0], ![2, 1, 0, 4], ![2, 2, -2, 1], ![2, 2, -2, 3], ![2, 2, -1, 0], ![2, 2, -1, 4]],
    [![2, 0, 1, 0], ![2, 0, 2, -1], ![2, 1, 0, 0], ![2, 1, 2, -2], ![2, 2, 0, -1], ![2, 2, 1, -2]],
    [![0, 0, 1, 4], ![0, 0, 2, 3], ![0, 0, 3, 2], ![0, 1, 0, 4], ![0, 1, 4, 2], ![0, 2, -1, 4], ![0, 2, 3, 2], ![0, 3, -2, 4], ![0, 3, 2, 2], ![0, 4, -1, 4], ![0, 4, 0, 3], ![0, 4, 1, 2]],
    [![0, 0, 1, 4], ![0, 0, 2, 3], ![0, 0, 3, 2], ![1, 0, 0, 4], ![1, 0, 4, 2], ![2, 0, 1, 4], ![2, 0, 2, 3], ![2, 0, 3, 2]],
    [![0, 1, 0, 4], ![0, 2, -1, 4], ![1, 0, 0, 4], ![1, 2, -2, 4], ![2, 1, 0, 4], ![2, 2, -1, 4]],
    [![0, 1, 4, -2], ![0, 2, 3, -2], ![0, 3, 2, -2], ![1, 0, 4, -2], ![1, 4, 2, -2], ![2, 1, 4, -2], ![2, 2, 3, -2], ![2, 3, 2, -2]],
    [![2, 0, 3, -2], ![2, 1, 2, -2], ![2, 1, 4, -2], ![2, 2, 3, -2]],
    [![0, 0, 4, -1], ![0, 0, 4, 1], ![0, 1, 4, -2], ![0, 1, 4, 2], ![0, 2, 3, -2], ![0, 2, 3, 2], ![0, 3, 2, -2], ![0, 3, 2, 2], ![0, 4, 2, -1], ![0, 4, 2, 1]],
    [![0, 0, 4, -1], ![0, 0, 4, 1], ![1, 0, 4, -2], ![1, 0, 4, 2], ![2, 0, 4, -1], ![2, 0, 4, 1]],
    [![0, 4, -2, 1], ![0, 4, -2, 3], ![1, 4, -2, 0], ![1, 4, -2, 4], ![2, 4, -2, 1], ![2, 4, -2, 3]],
    [![2, 2, -2, 1], ![2, 2, -2, 3], ![2, 3, -2, 0], ![2, 3, -2, 4], ![2, 4, -2, 1], ![2, 4, -2, 3]],
    [![0, 3, -2, 4], ![1, 2, -2, 4], ![1, 4, -2, 4], ![2, 3, -2, 4]],
    [![0, 4, -1, 0], ![0, 4, 0, -1], ![0, 4, 1, -2], ![1, 4, -2, 0], ![1, 4, 2, -2], ![2, 4, -1, 0], ![2, 4, 0, -1], ![2, 4, 1, -2]],
    [![2, 2, -1, 0], ![2, 2, 0, -1], ![2, 2, 1, -2], ![2, 3, -2, 0], ![2, 3, 2, -2], ![2, 4, -1, 0], ![2, 4, 0, -1], ![2, 4, 1, -2]],
    [![0, 4, -2, 1], ![0, 4, -2, 3], ![0, 4, -1, 0], ![0, 4, -1, 4], ![0, 4, 0, -1], ![0, 4, 0, 3], ![0, 4, 1, -2], ![0, 4, 1, 2], ![0, 4, 2, -1], ![0, 4, 2, 1]],
    [![2, -2, 1, 4], ![2, -2, 2, 3], ![2, -2, 3, 2], ![2, -1, 0, 4], ![2, -1, 4, 2], ![2, 0, 1, 4], ![2, 0, 2, 3], ![2, 0, 3, 2]],
    [![2, -2, 1, 4], ![3, -2, 0, 4], ![3, -2, 2, 4], ![4, -2, 1, 4]],
    [![2, -2, 2, 3], ![2, -2, 3, 2], ![3, -2, 2, 4], ![3, -2, 4, 2], ![4, -2, 2, 3], ![4, -2, 3, 2]],
    [![2, -1, 4, -2], ![3, -2, 4, -2], ![3, 0, 4, -2], ![4, -1, 4, -2]],
    [![2, -2, 4, -1], ![2, -2, 4, 1], ![2, -1, 4, -2], ![2, -1, 4, 2], ![2, 0, 4, -1], ![2, 0, 4, 1]],
    [![2, -2, 4, -1], ![2, -2, 4, 1], ![3, -2, 4, -2], ![3, -2, 4, 2], ![4, -2, 4, -1], ![4, -2, 4, 1]],
    [![2, 0, 0, 1], ![2, 0, 0, 3], ![3, 0, 0, 0], ![3, 0, 0, 4], ![4, 0, 0, 1], ![4, 0, 0, 3]],
    [![4, -2, 0, 1], ![4, -2, 0, 3], ![4, -1, 0, 0], ![4, -1, 0, 4], ![4, 0, 0, 1], ![4, 0, 0, 3]],
    [![2, -1, 0, 4], ![3, -2, 0, 4], ![3, 0, 0, 4], ![4, -1, 0, 4]],
    [![2, 0, 1, 0], ![2, 0, 2, -1], ![2, 0, 3, -2], ![3, 0, 0, 0], ![3, 0, 4, -2], ![4, 0, 1, 0], ![4, 0, 2, -1], ![4, 0, 3, -2]],
    [![4, -2, 1, 0], ![4, -2, 2, -1], ![4, -2, 3, -2], ![4, -1, 0, 0], ![4, -1, 4, -2], ![4, 0, 1, 0], ![4, 0, 2, -1], ![4, 0, 3, -2]],
    [![2, 0, 0, 1], ![2, 0, 0, 3], ![2, 0, 1, 0], ![2, 0, 1, 4], ![2, 0, 2, -1], ![2, 0, 2, 3], ![2, 0, 3, -2], ![2, 0, 3, 2], ![2, 0, 4, -1], ![2, 0, 4, 1]],
    [![2, 0, 0, 1], ![2, 0, 0, 3], ![3, 0, 0, 0], ![3, 0, 0, 4], ![4, 0, 0, 1], ![4, 0, 0, 3]],
    [![2, 0, 1, 0], ![2, 0, 2, -1], ![3, 0, 0, 0], ![3, 0, 2, -2], ![4, 0, 1, 0], ![4, 0, 2, -1]],
    [![2, -2, 1, 4], ![2, -2, 2, 3], ![2, -2, 3, 2], ![2, -1, 0, 4], ![2, -1, 4, 2], ![2, 0, 1, 4], ![2, 0, 2, 3], ![2, 0, 3, 2]],
    [![2, -1, 4, -2], ![3, -2, 4, -2], ![3, 0, 4, -2], ![4, -1, 4, -2]],
    [![2, 0, 3, -2], ![3, 0, 2, -2], ![3, 0, 4, -2], ![4, 0, 3, -2]],
    [![2, -2, 4, -1], ![2, -2, 4, 1], ![2, -1, 4, -2], ![2, -1, 4, 2], ![2, 0, 4, -1], ![2, 0, 4, 1]],
    [![4, -2, 0, 1], ![4, -2, 0, 3], ![4, -2, 1, 0], ![4, -2, 1, 4], ![4, -2, 2, -1], ![4, -2, 2, 3], ![4, -2, 3, -2], ![4, -2, 3, 2], ![4, -2, 4, -1], ![4, -2, 4, 1]],
    [![2, -2, 1, 4], ![2, -2, 2, 3], ![2, -2, 3, 2], ![3, -2, 0, 4], ![3, -2, 4, 2], ![4, -2, 1, 4], ![4, -2, 2, 3], ![4, -2, 3, 2]],
    [![2, -2, 4, -1], ![2, -2, 4, 1], ![3, -2, 4, -2], ![3, -2, 4, 2], ![4, -2, 4, -1], ![4, -2, 4, 1]],
    [![4, -2, 0, 1], ![4, -2, 0, 3], ![4, -1, 0, 0], ![4, -1, 0, 4], ![4, 0, 0, 1], ![4, 0, 0, 3]],
    [![2, -1, 0, 4], ![3, -2, 0, 4], ![3, 0, 0, 4], ![4, -1, 0, 4]],
    [![4, -2, 1, 0], ![4, -2, 2, -1], ![4, -2, 3, -2], ![4, -1, 0, 0], ![4, -1, 4, -2], ![4, 0, 1, 0], ![4, 0, 2, -1], ![4, 0, 3, -2]],
    [![2, 0, -1, 4], ![2, 1, -2, 4], ![2, 1, 0, 4], ![2, 2, -1, 4]],
    [![2, 0, -1, 4], ![3, 0, -2, 4], ![3, 0, 0, 4], ![4, 0, -1, 4]],
    [![2, 1, -2, 4], ![3, 0, -2, 4], ![3, 2, -2, 4], ![4, 1, -2, 4]],
    [![2, 1, 0, 0], ![2, 2, -1, 0], ![3, 0, 0, 0], ![3, 2, -2, 0], ![4, 1, 0, 0], ![4, 2, -1, 0]],
    [![4, 0, -1, 0], ![4, 1, -2, 0], ![4, 1, 0, 0], ![4, 2, -1, 0]],
    [![2, 0, 0, 1], ![2, 0, 0, 3], ![2, 1, 0, 0], ![2, 1, 0, 4], ![2, 2, -2, 1], ![2, 2, -2, 3], ![2, 2, -1, 0], ![2, 2, -1, 4]],
    [![2, 0, 0, 1], ![2, 0, 0, 3], ![3, 0, 0, 0], ![3, 0, 0, 4], ![4, 0, 0, 1], ![4, 0, 0, 3]],
    [![2, 1, 0, 0], ![3, 0, 0, 0], ![3, 2, 0, 0], ![4, 1, 0, 0]],
    [![2, 0, -1, 4], ![2, 1, -2, 4], ![2, 1, 0, 4], ![2, 2, -1, 4]],
    [![2, 2, -2, 1], ![2, 2, -2, 3], ![3, 2, -2, 0], ![3, 2, -2, 4], ![4, 2, -2, 1], ![4, 2, -2, 3]],
    [![2, 2, -1, 0], ![3, 2, -2, 0], ![3, 2, 0, 0], ![4, 2, -1, 0]],
    [![4, 0, -1, 0], ![4, 0, -1, 4], ![4, 0, 0, 1], ![4, 0, 0, 3], ![4, 1, -2, 0], ![4, 1, -2, 4], ![4, 2, -2, 1], ![4, 2, -2, 3]],
    [![2, 0, -1, 4], ![2, 1, -2, 4], ![3, 0, 0, 4], ![3, 2, -2, 4], ![4, 0, -1, 4], ![4, 1, -2, 4]],
    [![4, 0, -1, 0], ![4, 1, -2, 0], ![4, 1, 0, 0], ![4, 2, -1, 0]],
    [![2, 0, 1, 0], ![2, 0, 2, -1], ![2, 1, 0, 0], ![2, 1, 2, -2], ![2, 2, 0, -1], ![2, 2, 1, -2]],
    [![2, 0, 1, 0], ![2, 0, 2, -1], ![3, 0, 0, 0], ![3, 0, 2, -2], ![4, 0, 1, 0], ![4, 0, 2, -1]],
    [![2, 1, 0, 0], ![3, 0, 0, 0], ![3, 2, 0, 0], ![4, 1, 0, 0]],
    [![2, 1, 2, -2], ![3, 0, 2, -2], ![3, 2, 2, -2], ![4, 1, 2, -2]],
    [![2, 2, 0, -1], ![2, 2, 1, -2], ![3, 2, 0, 0], ![3, 2, 2, -2], ![4, 2, 0, -1], ![4, 2, 1, -2]],
    [![4, 0, 1, 0], ![4, 0, 2, -1], ![4, 1, 0, 0], ![4, 1, 2, -2], ![4, 2, 0, -1], ![4, 2, 1, -2]]]

def edgesAt (s : Stage) (f : FaceId) : List Z4 :=
  if s=0 then R148FaceBoundaryWitnessData.faceEdges f else fourEdges f

def rimAt (s : Stage) (f : FaceId) : Set R4 := ⋃ e ∈ edgesAt s f, closedCell e

def edgeCheck (s : Stage) (f : FaceId) : Bool :=
  (edgesAt s f).all fun e => decide (degree e=1) &&
    (squaresAt s f).any fun u => decide (smallCellInside e u)

private theorem edges0_0 : edgeCheck 0 0 = true := by decide +kernel
private theorem edges0_1 : edgeCheck 0 1 = true := by decide +kernel
private theorem edges0_2 : edgeCheck 0 2 = true := by decide +kernel
private theorem edges0_3 : edgeCheck 0 3 = true := by decide +kernel
private theorem edges0_4 : edgeCheck 0 4 = true := by decide +kernel
private theorem edges0_5 : edgeCheck 0 5 = true := by decide +kernel
private theorem edges0_6 : edgeCheck 0 6 = true := by decide +kernel
private theorem edges0_7 : edgeCheck 0 7 = true := by decide +kernel
private theorem edges0_8 : edgeCheck 0 8 = true := by decide +kernel
private theorem edges0_9 : edgeCheck 0 9 = true := by decide +kernel
private theorem edges0_10 : edgeCheck 0 10 = true := by decide +kernel
private theorem edges0_11 : edgeCheck 0 11 = true := by decide +kernel
private theorem edges0_12 : edgeCheck 0 12 = true := by decide +kernel
private theorem edges0_13 : edgeCheck 0 13 = true := by decide +kernel
private theorem edges0_14 : edgeCheck 0 14 = true := by decide +kernel
private theorem edges0_15 : edgeCheck 0 15 = true := by decide +kernel
private theorem edges0_16 : edgeCheck 0 16 = true := by decide +kernel
private theorem edges0_17 : edgeCheck 0 17 = true := by decide +kernel
private theorem edges0_18 : edgeCheck 0 18 = true := by decide +kernel
private theorem edges0_19 : edgeCheck 0 19 = true := by decide +kernel
private theorem edges0_20 : edgeCheck 0 20 = true := by decide +kernel
private theorem edges0_21 : edgeCheck 0 21 = true := by decide +kernel
private theorem edges0_22 : edgeCheck 0 22 = true := by decide +kernel
private theorem edges0_23 : edgeCheck 0 23 = true := by decide +kernel
private theorem edges0_24 : edgeCheck 0 24 = true := by decide +kernel
private theorem edges0_25 : edgeCheck 0 25 = true := by decide +kernel
private theorem edges0_26 : edgeCheck 0 26 = true := by decide +kernel
private theorem edges0_27 : edgeCheck 0 27 = true := by decide +kernel
private theorem edges0_28 : edgeCheck 0 28 = true := by decide +kernel
private theorem edges0_29 : edgeCheck 0 29 = true := by decide +kernel
private theorem edges0_30 : edgeCheck 0 30 = true := by decide +kernel
private theorem edges0_31 : edgeCheck 0 31 = true := by decide +kernel
private theorem edges0_32 : edgeCheck 0 32 = true := by decide +kernel
private theorem edges0_33 : edgeCheck 0 33 = true := by decide +kernel
private theorem edges0_34 : edgeCheck 0 34 = true := by decide +kernel
private theorem edges0_35 : edgeCheck 0 35 = true := by decide +kernel
private theorem edges0_36 : edgeCheck 0 36 = true := by decide +kernel
private theorem edges0_37 : edgeCheck 0 37 = true := by decide +kernel
private theorem edges0_38 : edgeCheck 0 38 = true := by decide +kernel
private theorem edges0_39 : edgeCheck 0 39 = true := by decide +kernel
private theorem edges0_40 : edgeCheck 0 40 = true := by decide +kernel
private theorem edges0_41 : edgeCheck 0 41 = true := by decide +kernel
private theorem edges0_42 : edgeCheck 0 42 = true := by decide +kernel
private theorem edges0_43 : edgeCheck 0 43 = true := by decide +kernel
private theorem edges0_44 : edgeCheck 0 44 = true := by decide +kernel
private theorem edges0_45 : edgeCheck 0 45 = true := by decide +kernel
private theorem edges0_46 : edgeCheck 0 46 = true := by decide +kernel
private theorem edges0_47 : edgeCheck 0 47 = true := by decide +kernel
private theorem edges0_48 : edgeCheck 0 48 = true := by decide +kernel
private theorem edges0_49 : edgeCheck 0 49 = true := by decide +kernel
private theorem edges0_50 : edgeCheck 0 50 = true := by decide +kernel
private theorem edges0_51 : edgeCheck 0 51 = true := by decide +kernel
private theorem edges0_52 : edgeCheck 0 52 = true := by decide +kernel
private theorem edges0_53 : edgeCheck 0 53 = true := by decide +kernel
private theorem edges0_54 : edgeCheck 0 54 = true := by decide +kernel
private theorem edges0_55 : edgeCheck 0 55 = true := by decide +kernel
private theorem edges0_56 : edgeCheck 0 56 = true := by decide +kernel
private theorem edges0_57 : edgeCheck 0 57 = true := by decide +kernel
private theorem edges0_58 : edgeCheck 0 58 = true := by decide +kernel
private theorem edges0_59 : edgeCheck 0 59 = true := by decide +kernel
private theorem edges0_60 : edgeCheck 0 60 = true := by decide +kernel
private theorem edges0_61 : edgeCheck 0 61 = true := by decide +kernel
private theorem edges0_62 : edgeCheck 0 62 = true := by decide +kernel
private theorem edges0_63 : edgeCheck 0 63 = true := by decide +kernel
private theorem edges0_64 : edgeCheck 0 64 = true := by decide +kernel
private theorem edges0_65 : edgeCheck 0 65 = true := by decide +kernel
private theorem edges0_66 : edgeCheck 0 66 = true := by decide +kernel
private theorem edges0_67 : edgeCheck 0 67 = true := by decide +kernel
private theorem edges0_68 : edgeCheck 0 68 = true := by decide +kernel
private theorem edges0_69 : edgeCheck 0 69 = true := by decide +kernel
private theorem edges0_70 : edgeCheck 0 70 = true := by decide +kernel
private theorem edges0_71 : edgeCheck 0 71 = true := by decide +kernel
private theorem edges0_72 : edgeCheck 0 72 = true := by decide +kernel
private theorem edges0_73 : edgeCheck 0 73 = true := by decide +kernel
private theorem edges0_74 : edgeCheck 0 74 = true := by decide +kernel
private theorem edges0_75 : edgeCheck 0 75 = true := by decide +kernel
private theorem edges1_0 : edgeCheck 1 0 = true := by decide +kernel
private theorem edges1_1 : edgeCheck 1 1 = true := by decide +kernel
private theorem edges1_2 : edgeCheck 1 2 = true := by decide +kernel
private theorem edges1_3 : edgeCheck 1 3 = true := by decide +kernel
private theorem edges1_4 : edgeCheck 1 4 = true := by decide +kernel
private theorem edges1_5 : edgeCheck 1 5 = true := by decide +kernel
private theorem edges1_6 : edgeCheck 1 6 = true := by decide +kernel
private theorem edges1_7 : edgeCheck 1 7 = true := by decide +kernel
private theorem edges1_8 : edgeCheck 1 8 = true := by decide +kernel
private theorem edges1_9 : edgeCheck 1 9 = true := by decide +kernel
private theorem edges1_10 : edgeCheck 1 10 = true := by decide +kernel
private theorem edges1_11 : edgeCheck 1 11 = true := by decide +kernel
private theorem edges1_12 : edgeCheck 1 12 = true := by decide +kernel
private theorem edges1_13 : edgeCheck 1 13 = true := by decide +kernel
private theorem edges1_14 : edgeCheck 1 14 = true := by decide +kernel
private theorem edges1_15 : edgeCheck 1 15 = true := by decide +kernel
private theorem edges1_16 : edgeCheck 1 16 = true := by decide +kernel
private theorem edges1_17 : edgeCheck 1 17 = true := by decide +kernel
private theorem edges1_18 : edgeCheck 1 18 = true := by decide +kernel
private theorem edges1_19 : edgeCheck 1 19 = true := by decide +kernel
private theorem edges1_20 : edgeCheck 1 20 = true := by decide +kernel
private theorem edges1_21 : edgeCheck 1 21 = true := by decide +kernel
private theorem edges1_22 : edgeCheck 1 22 = true := by decide +kernel
private theorem edges1_23 : edgeCheck 1 23 = true := by decide +kernel
private theorem edges1_24 : edgeCheck 1 24 = true := by decide +kernel
private theorem edges1_25 : edgeCheck 1 25 = true := by decide +kernel
private theorem edges1_26 : edgeCheck 1 26 = true := by decide +kernel
private theorem edges1_27 : edgeCheck 1 27 = true := by decide +kernel
private theorem edges1_28 : edgeCheck 1 28 = true := by decide +kernel
private theorem edges1_29 : edgeCheck 1 29 = true := by decide +kernel
private theorem edges1_30 : edgeCheck 1 30 = true := by decide +kernel
private theorem edges1_31 : edgeCheck 1 31 = true := by decide +kernel
private theorem edges1_32 : edgeCheck 1 32 = true := by decide +kernel
private theorem edges1_33 : edgeCheck 1 33 = true := by decide +kernel
private theorem edges1_34 : edgeCheck 1 34 = true := by decide +kernel
private theorem edges1_35 : edgeCheck 1 35 = true := by decide +kernel
private theorem edges1_36 : edgeCheck 1 36 = true := by decide +kernel
private theorem edges1_37 : edgeCheck 1 37 = true := by decide +kernel
private theorem edges1_38 : edgeCheck 1 38 = true := by decide +kernel
private theorem edges1_39 : edgeCheck 1 39 = true := by decide +kernel
private theorem edges1_40 : edgeCheck 1 40 = true := by decide +kernel
private theorem edges1_41 : edgeCheck 1 41 = true := by decide +kernel
private theorem edges1_42 : edgeCheck 1 42 = true := by decide +kernel
private theorem edges1_43 : edgeCheck 1 43 = true := by decide +kernel
private theorem edges1_44 : edgeCheck 1 44 = true := by decide +kernel
private theorem edges1_45 : edgeCheck 1 45 = true := by decide +kernel
private theorem edges1_46 : edgeCheck 1 46 = true := by decide +kernel
private theorem edges1_47 : edgeCheck 1 47 = true := by decide +kernel
private theorem edges1_48 : edgeCheck 1 48 = true := by decide +kernel
private theorem edges1_49 : edgeCheck 1 49 = true := by decide +kernel
private theorem edges1_50 : edgeCheck 1 50 = true := by decide +kernel
private theorem edges1_51 : edgeCheck 1 51 = true := by decide +kernel
private theorem edges1_52 : edgeCheck 1 52 = true := by decide +kernel
private theorem edges1_53 : edgeCheck 1 53 = true := by decide +kernel
private theorem edges1_54 : edgeCheck 1 54 = true := by decide +kernel
private theorem edges1_55 : edgeCheck 1 55 = true := by decide +kernel
private theorem edges1_56 : edgeCheck 1 56 = true := by decide +kernel
private theorem edges1_57 : edgeCheck 1 57 = true := by decide +kernel
private theorem edges1_58 : edgeCheck 1 58 = true := by decide +kernel
private theorem edges1_59 : edgeCheck 1 59 = true := by decide +kernel
private theorem edges1_60 : edgeCheck 1 60 = true := by decide +kernel
private theorem edges1_61 : edgeCheck 1 61 = true := by decide +kernel
private theorem edges1_62 : edgeCheck 1 62 = true := by decide +kernel
private theorem edges1_63 : edgeCheck 1 63 = true := by decide +kernel
private theorem edges1_64 : edgeCheck 1 64 = true := by decide +kernel
private theorem edges1_65 : edgeCheck 1 65 = true := by decide +kernel
private theorem edges1_66 : edgeCheck 1 66 = true := by decide +kernel
private theorem edges1_67 : edgeCheck 1 67 = true := by decide +kernel
private theorem edges1_68 : edgeCheck 1 68 = true := by decide +kernel
private theorem edges1_69 : edgeCheck 1 69 = true := by decide +kernel
private theorem edges1_70 : edgeCheck 1 70 = true := by decide +kernel
private theorem edges1_71 : edgeCheck 1 71 = true := by decide +kernel
private theorem edges1_72 : edgeCheck 1 72 = true := by decide +kernel
private theorem edges1_73 : edgeCheck 1 73 = true := by decide +kernel
private theorem edges1_74 : edgeCheck 1 74 = true := by decide +kernel
private theorem edges1_75 : edgeCheck 1 75 = true := by decide +kernel

theorem checkedEdges (s : Stage) (f : FaceId) : edgeCheck s f = true := by
  fin_cases s
  · fin_cases f
    · exact edges0_0
    · exact edges0_1
    · exact edges0_2
    · exact edges0_3
    · exact edges0_4
    · exact edges0_5
    · exact edges0_6
    · exact edges0_7
    · exact edges0_8
    · exact edges0_9
    · exact edges0_10
    · exact edges0_11
    · exact edges0_12
    · exact edges0_13
    · exact edges0_14
    · exact edges0_15
    · exact edges0_16
    · exact edges0_17
    · exact edges0_18
    · exact edges0_19
    · exact edges0_20
    · exact edges0_21
    · exact edges0_22
    · exact edges0_23
    · exact edges0_24
    · exact edges0_25
    · exact edges0_26
    · exact edges0_27
    · exact edges0_28
    · exact edges0_29
    · exact edges0_30
    · exact edges0_31
    · exact edges0_32
    · exact edges0_33
    · exact edges0_34
    · exact edges0_35
    · exact edges0_36
    · exact edges0_37
    · exact edges0_38
    · exact edges0_39
    · exact edges0_40
    · exact edges0_41
    · exact edges0_42
    · exact edges0_43
    · exact edges0_44
    · exact edges0_45
    · exact edges0_46
    · exact edges0_47
    · exact edges0_48
    · exact edges0_49
    · exact edges0_50
    · exact edges0_51
    · exact edges0_52
    · exact edges0_53
    · exact edges0_54
    · exact edges0_55
    · exact edges0_56
    · exact edges0_57
    · exact edges0_58
    · exact edges0_59
    · exact edges0_60
    · exact edges0_61
    · exact edges0_62
    · exact edges0_63
    · exact edges0_64
    · exact edges0_65
    · exact edges0_66
    · exact edges0_67
    · exact edges0_68
    · exact edges0_69
    · exact edges0_70
    · exact edges0_71
    · exact edges0_72
    · exact edges0_73
    · exact edges0_74
    · exact edges0_75
  · fin_cases f
    · exact edges1_0
    · exact edges1_1
    · exact edges1_2
    · exact edges1_3
    · exact edges1_4
    · exact edges1_5
    · exact edges1_6
    · exact edges1_7
    · exact edges1_8
    · exact edges1_9
    · exact edges1_10
    · exact edges1_11
    · exact edges1_12
    · exact edges1_13
    · exact edges1_14
    · exact edges1_15
    · exact edges1_16
    · exact edges1_17
    · exact edges1_18
    · exact edges1_19
    · exact edges1_20
    · exact edges1_21
    · exact edges1_22
    · exact edges1_23
    · exact edges1_24
    · exact edges1_25
    · exact edges1_26
    · exact edges1_27
    · exact edges1_28
    · exact edges1_29
    · exact edges1_30
    · exact edges1_31
    · exact edges1_32
    · exact edges1_33
    · exact edges1_34
    · exact edges1_35
    · exact edges1_36
    · exact edges1_37
    · exact edges1_38
    · exact edges1_39
    · exact edges1_40
    · exact edges1_41
    · exact edges1_42
    · exact edges1_43
    · exact edges1_44
    · exact edges1_45
    · exact edges1_46
    · exact edges1_47
    · exact edges1_48
    · exact edges1_49
    · exact edges1_50
    · exact edges1_51
    · exact edges1_52
    · exact edges1_53
    · exact edges1_54
    · exact edges1_55
    · exact edges1_56
    · exact edges1_57
    · exact edges1_58
    · exact edges1_59
    · exact edges1_60
    · exact edges1_61
    · exact edges1_62
    · exact edges1_63
    · exact edges1_64
    · exact edges1_65
    · exact edges1_66
    · exact edges1_67
    · exact edges1_68
    · exact edges1_69
    · exact edges1_70
    · exact edges1_71
    · exact edges1_72
    · exact edges1_73
    · exact edges1_74
    · exact edges1_75

def neighbors : FaceId → List FaceId :=
  ![[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 26, 27, 29, 30],
    [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 26, 27, 29, 30],
    [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 26, 27, 29, 30],
    [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 26, 27],
    [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 26, 27],
    [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30],
    [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30],
    [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16],
    [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22, 26, 27],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 26, 27, 29, 30],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 26],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 26, 27, 29, 30],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 22, 26, 27, 29],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31],
    [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31],
    [0, 1, 2, 5, 6, 9, 11, 12, 14, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31],
    [5, 6, 9, 11, 12, 14, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31],
    [5, 6, 9, 12, 14, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31],
    [5, 6, 9, 12, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31],
    [0, 1, 2, 5, 6, 8, 9, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31],
    [0, 1, 2, 5, 6, 9, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31],
    [9, 12, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31],
    [9, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31],
    [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31],
    [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31],
    [5, 6, 9, 12, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31],
    [0, 1, 2, 5, 6, 9, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31],
    [0, 1, 2, 5, 6, 9, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31],
    [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30],
    [33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 47, 48, 50, 53, 55],
    [32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 47, 48, 50, 53, 55],
    [32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 47, 48, 50, 53, 55],
    [32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 50, 53],
    [32, 33, 34, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 53, 54, 55],
    [32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 53, 54, 55],
    [32, 33, 34, 35, 36, 37, 39, 40, 41, 42, 43, 50],
    [32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 50],
    [32, 33, 34, 35, 36, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 53, 55],
    [32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 47, 50, 53],
    [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 47, 50, 53],
    [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55],
    [32, 33, 34, 35, 36, 37, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55],
    [32, 33, 34, 36, 37, 40, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55],
    [36, 37, 40, 43, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55],
    [32, 33, 34, 36, 37, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55],
    [32, 33, 34, 36, 37, 40, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55],
    [43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55],
    [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55],
    [36, 37, 40, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55],
    [43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55],
    [32, 33, 34, 35, 36, 37, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55],
    [36, 37, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55],
    [32, 33, 34, 36, 37, 40, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54],
    [57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 69],
    [56, 58, 59, 60, 61, 62, 63, 65, 66, 67, 69],
    [56, 57, 59, 60, 61, 62, 63, 65, 66, 67, 69],
    [56, 57, 58, 60, 61, 62, 65, 67],
    [56, 57, 58, 59, 61, 62, 65, 67],
    [56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69],
    [56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69],
    [56, 57, 58, 61, 62, 64, 65, 66, 67, 68, 69],
    [61, 62, 63, 65, 66, 67, 68, 69],
    [56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69],
    [56, 57, 58, 61, 62, 63, 64, 65, 67, 68, 69],
    [56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69],
    [61, 62, 63, 64, 65, 66, 67, 69],
    [56, 57, 58, 61, 62, 63, 64, 65, 66, 67, 68],
    [71, 72, 73, 74, 75],
    [70, 72, 73, 74, 75],
    [70, 71, 73, 74, 75],
    [70, 71, 72, 74, 75],
    [70, 71, 72, 73, 75],
    [70, 71, 72, 73, 74]]

def contextCheck (c : Context) : Prop :=
  ∀ f g : FaceId, IsFaceAt c f → IsFaceAt c g → f ≠ g → g ∈ neighbors f

private instance (c : Context) : Decidable (contextCheck c) := by
  unfold contextCheck
  infer_instance

private theorem context0 : contextCheck 0 := by decide +kernel
private theorem context1 : contextCheck 1 := by decide +kernel
private theorem context2 : contextCheck 2 := by decide +kernel
private theorem context3 : contextCheck 3 := by decide +kernel
private theorem context4 : contextCheck 4 := by decide +kernel
private theorem context5 : contextCheck 5 := by decide +kernel
private theorem context6 : contextCheck 6 := by decide +kernel
private theorem context7 : contextCheck 7 := by decide +kernel
private theorem context8 : contextCheck 8 := by decide +kernel
private theorem context9 : contextCheck 9 := by decide +kernel
private theorem context10 : contextCheck 10 := by decide +kernel
private theorem context11 : contextCheck 11 := by decide +kernel
private theorem context12 : contextCheck 12 := by decide +kernel
private theorem context13 : contextCheck 13 := by decide +kernel
private theorem context14 : contextCheck 14 := by decide +kernel
private theorem context15 : contextCheck 15 := by decide +kernel
private theorem context16 : contextCheck 16 := by decide +kernel
private theorem context17 : contextCheck 17 := by decide +kernel
private theorem context18 : contextCheck 18 := by decide +kernel
private theorem context19 : contextCheck 19 := by decide +kernel
private theorem context20 : contextCheck 20 := by decide +kernel
private theorem context21 : contextCheck 21 := by decide +kernel
private theorem context22 : contextCheck 22 := by decide +kernel
private theorem context23 : contextCheck 23 := by decide +kernel
private theorem context24 : contextCheck 24 := by decide +kernel
private theorem context25 : contextCheck 25 := by decide +kernel
private theorem context26 : contextCheck 26 := by decide +kernel
private theorem context27 : contextCheck 27 := by decide +kernel
private theorem context28 : contextCheck 28 := by decide +kernel
private theorem context29 : contextCheck 29 := by decide +kernel
private theorem context30 : contextCheck 30 := by decide +kernel
private theorem context31 : contextCheck 31 := by decide +kernel

theorem checkedContext (c : Context) : contextCheck c := by
  fin_cases c
  · exact context0
  · exact context1
  · exact context2
  · exact context3
  · exact context4
  · exact context5
  · exact context6
  · exact context7
  · exact context8
  · exact context9
  · exact context10
  · exact context11
  · exact context12
  · exact context13
  · exact context14
  · exact context15
  · exact context16
  · exact context17
  · exact context18
  · exact context19
  · exact context20
  · exact context21
  · exact context22
  · exact context23
  · exact context24
  · exact context25
  · exact context26
  · exact context27
  · exact context28
  · exact context29
  · exact context30
  · exact context31

def cellPairApart (u v : Z4) : Prop := ∃ k : Fin 4,
  min (squareHigh u k) (squareHigh v k) < max (squareLow u k) (squareLow v k)

def cellPairUnder (u v e : Z4) : Prop := ∀ k : Fin 4,
  squareLow e k ≤ max (squareLow u k) (squareLow v k) ∧
    min (squareHigh u k) (squareHigh v k) ≤ squareHigh e k

instance (u v : Z4) : Decidable (cellPairApart u v) := by unfold cellPairApart; infer_instance
instance (u v e : Z4) : Decidable (cellPairUnder u v e) := by unfold cellPairUnder; infer_instance

def pairCheck (s : Stage) (f : FaceId) : Bool :=
  (neighbors f).all fun g => (squaresAt s f).all fun u => (squaresAt s g).all fun v =>
    decide (cellPairApart u v) || (edgesAt s f).any fun e => decide (cellPairUnder u v e)

private theorem pairs0_0 : pairCheck 0 0 = true := by decide +kernel
private theorem pairs0_1 : pairCheck 0 1 = true := by decide +kernel
private theorem pairs0_2 : pairCheck 0 2 = true := by decide +kernel
private theorem pairs0_3 : pairCheck 0 3 = true := by decide +kernel
private theorem pairs0_4 : pairCheck 0 4 = true := by decide +kernel
private theorem pairs0_5 : pairCheck 0 5 = true := by decide +kernel
private theorem pairs0_6 : pairCheck 0 6 = true := by decide +kernel
private theorem pairs0_7 : pairCheck 0 7 = true := by decide +kernel
private theorem pairs0_8 : pairCheck 0 8 = true := by decide +kernel
private theorem pairs0_9 : pairCheck 0 9 = true := by decide +kernel
private theorem pairs0_10 : pairCheck 0 10 = true := by decide +kernel
private theorem pairs0_11 : pairCheck 0 11 = true := by decide +kernel
private theorem pairs0_12 : pairCheck 0 12 = true := by decide +kernel
private theorem pairs0_13 : pairCheck 0 13 = true := by decide +kernel
private theorem pairs0_14 : pairCheck 0 14 = true := by decide +kernel
private theorem pairs0_15 : pairCheck 0 15 = true := by decide +kernel
private theorem pairs0_16 : pairCheck 0 16 = true := by decide +kernel
private theorem pairs0_17 : pairCheck 0 17 = true := by decide +kernel
private theorem pairs0_18 : pairCheck 0 18 = true := by decide +kernel
private theorem pairs0_19 : pairCheck 0 19 = true := by decide +kernel
private theorem pairs0_20 : pairCheck 0 20 = true := by decide +kernel
private theorem pairs0_21 : pairCheck 0 21 = true := by decide +kernel
private theorem pairs0_22 : pairCheck 0 22 = true := by decide +kernel
private theorem pairs0_23 : pairCheck 0 23 = true := by decide +kernel
private theorem pairs0_24 : pairCheck 0 24 = true := by decide +kernel
private theorem pairs0_25 : pairCheck 0 25 = true := by decide +kernel
private theorem pairs0_26 : pairCheck 0 26 = true := by decide +kernel
private theorem pairs0_27 : pairCheck 0 27 = true := by decide +kernel
private theorem pairs0_28 : pairCheck 0 28 = true := by decide +kernel
private theorem pairs0_29 : pairCheck 0 29 = true := by decide +kernel
private theorem pairs0_30 : pairCheck 0 30 = true := by decide +kernel
private theorem pairs0_31 : pairCheck 0 31 = true := by decide +kernel
private theorem pairs0_32 : pairCheck 0 32 = true := by decide +kernel
private theorem pairs0_33 : pairCheck 0 33 = true := by decide +kernel
private theorem pairs0_34 : pairCheck 0 34 = true := by decide +kernel
private theorem pairs0_35 : pairCheck 0 35 = true := by decide +kernel
private theorem pairs0_36 : pairCheck 0 36 = true := by decide +kernel
private theorem pairs0_37 : pairCheck 0 37 = true := by decide +kernel
private theorem pairs0_38 : pairCheck 0 38 = true := by decide +kernel
private theorem pairs0_39 : pairCheck 0 39 = true := by decide +kernel
private theorem pairs0_40 : pairCheck 0 40 = true := by decide +kernel
private theorem pairs0_41 : pairCheck 0 41 = true := by decide +kernel
private theorem pairs0_42 : pairCheck 0 42 = true := by decide +kernel
private theorem pairs0_43 : pairCheck 0 43 = true := by decide +kernel
private theorem pairs0_44 : pairCheck 0 44 = true := by decide +kernel
private theorem pairs0_45 : pairCheck 0 45 = true := by decide +kernel
private theorem pairs0_46 : pairCheck 0 46 = true := by decide +kernel
private theorem pairs0_47 : pairCheck 0 47 = true := by decide +kernel
private theorem pairs0_48 : pairCheck 0 48 = true := by decide +kernel
private theorem pairs0_49 : pairCheck 0 49 = true := by decide +kernel
private theorem pairs0_50 : pairCheck 0 50 = true := by decide +kernel
private theorem pairs0_51 : pairCheck 0 51 = true := by decide +kernel
private theorem pairs0_52 : pairCheck 0 52 = true := by decide +kernel
private theorem pairs0_53 : pairCheck 0 53 = true := by decide +kernel
private theorem pairs0_54 : pairCheck 0 54 = true := by decide +kernel
private theorem pairs0_55 : pairCheck 0 55 = true := by decide +kernel
private theorem pairs0_56 : pairCheck 0 56 = true := by decide +kernel
private theorem pairs0_57 : pairCheck 0 57 = true := by decide +kernel
private theorem pairs0_58 : pairCheck 0 58 = true := by decide +kernel
private theorem pairs0_59 : pairCheck 0 59 = true := by decide +kernel
private theorem pairs0_60 : pairCheck 0 60 = true := by decide +kernel
private theorem pairs0_61 : pairCheck 0 61 = true := by decide +kernel
private theorem pairs0_62 : pairCheck 0 62 = true := by decide +kernel
private theorem pairs0_63 : pairCheck 0 63 = true := by decide +kernel
private theorem pairs0_64 : pairCheck 0 64 = true := by decide +kernel
private theorem pairs0_65 : pairCheck 0 65 = true := by decide +kernel
private theorem pairs0_66 : pairCheck 0 66 = true := by decide +kernel
private theorem pairs0_67 : pairCheck 0 67 = true := by decide +kernel
private theorem pairs0_68 : pairCheck 0 68 = true := by decide +kernel
private theorem pairs0_69 : pairCheck 0 69 = true := by decide +kernel
private theorem pairs0_70 : pairCheck 0 70 = true := by decide +kernel
private theorem pairs0_71 : pairCheck 0 71 = true := by decide +kernel
private theorem pairs0_72 : pairCheck 0 72 = true := by decide +kernel
private theorem pairs0_73 : pairCheck 0 73 = true := by decide +kernel
private theorem pairs0_74 : pairCheck 0 74 = true := by decide +kernel
private theorem pairs0_75 : pairCheck 0 75 = true := by decide +kernel
private theorem pairs1_0 : pairCheck 1 0 = true := by decide +kernel
private theorem pairs1_1 : pairCheck 1 1 = true := by decide +kernel
private theorem pairs1_2 : pairCheck 1 2 = true := by decide +kernel
private theorem pairs1_3 : pairCheck 1 3 = true := by decide +kernel
private theorem pairs1_4 : pairCheck 1 4 = true := by decide +kernel
private theorem pairs1_5 : pairCheck 1 5 = true := by decide +kernel
private theorem pairs1_6 : pairCheck 1 6 = true := by decide +kernel
private theorem pairs1_7 : pairCheck 1 7 = true := by decide +kernel
private theorem pairs1_8 : pairCheck 1 8 = true := by decide +kernel
private theorem pairs1_9 : pairCheck 1 9 = true := by decide +kernel
private theorem pairs1_10 : pairCheck 1 10 = true := by decide +kernel
private theorem pairs1_11 : pairCheck 1 11 = true := by decide +kernel
private theorem pairs1_12 : pairCheck 1 12 = true := by decide +kernel
private theorem pairs1_13 : pairCheck 1 13 = true := by decide +kernel
private theorem pairs1_14 : pairCheck 1 14 = true := by decide +kernel
private theorem pairs1_15 : pairCheck 1 15 = true := by decide +kernel
private theorem pairs1_16 : pairCheck 1 16 = true := by decide +kernel
private theorem pairs1_17 : pairCheck 1 17 = true := by decide +kernel
private theorem pairs1_18 : pairCheck 1 18 = true := by decide +kernel
private theorem pairs1_19 : pairCheck 1 19 = true := by decide +kernel
private theorem pairs1_20 : pairCheck 1 20 = true := by decide +kernel
private theorem pairs1_21 : pairCheck 1 21 = true := by decide +kernel
private theorem pairs1_22 : pairCheck 1 22 = true := by decide +kernel
private theorem pairs1_23 : pairCheck 1 23 = true := by decide +kernel
private theorem pairs1_24 : pairCheck 1 24 = true := by decide +kernel
private theorem pairs1_25 : pairCheck 1 25 = true := by decide +kernel
private theorem pairs1_26 : pairCheck 1 26 = true := by decide +kernel
private theorem pairs1_27 : pairCheck 1 27 = true := by decide +kernel
private theorem pairs1_28 : pairCheck 1 28 = true := by decide +kernel
private theorem pairs1_29 : pairCheck 1 29 = true := by decide +kernel
private theorem pairs1_30 : pairCheck 1 30 = true := by decide +kernel
private theorem pairs1_31 : pairCheck 1 31 = true := by decide +kernel
private theorem pairs1_32 : pairCheck 1 32 = true := by decide +kernel
private theorem pairs1_33 : pairCheck 1 33 = true := by decide +kernel
private theorem pairs1_34 : pairCheck 1 34 = true := by decide +kernel
private theorem pairs1_35 : pairCheck 1 35 = true := by decide +kernel
private theorem pairs1_36 : pairCheck 1 36 = true := by decide +kernel
private theorem pairs1_37 : pairCheck 1 37 = true := by decide +kernel
private theorem pairs1_38 : pairCheck 1 38 = true := by decide +kernel
private theorem pairs1_39 : pairCheck 1 39 = true := by decide +kernel
private theorem pairs1_40 : pairCheck 1 40 = true := by decide +kernel
private theorem pairs1_41 : pairCheck 1 41 = true := by decide +kernel
private theorem pairs1_42 : pairCheck 1 42 = true := by decide +kernel
private theorem pairs1_43 : pairCheck 1 43 = true := by decide +kernel
private theorem pairs1_44 : pairCheck 1 44 = true := by decide +kernel
private theorem pairs1_45 : pairCheck 1 45 = true := by decide +kernel
private theorem pairs1_46 : pairCheck 1 46 = true := by decide +kernel
private theorem pairs1_47 : pairCheck 1 47 = true := by decide +kernel
private theorem pairs1_48 : pairCheck 1 48 = true := by decide +kernel
private theorem pairs1_49 : pairCheck 1 49 = true := by decide +kernel
private theorem pairs1_50 : pairCheck 1 50 = true := by decide +kernel
private theorem pairs1_51 : pairCheck 1 51 = true := by decide +kernel
private theorem pairs1_52 : pairCheck 1 52 = true := by decide +kernel
private theorem pairs1_53 : pairCheck 1 53 = true := by decide +kernel
private theorem pairs1_54 : pairCheck 1 54 = true := by decide +kernel
private theorem pairs1_55 : pairCheck 1 55 = true := by decide +kernel
private theorem pairs1_56 : pairCheck 1 56 = true := by decide +kernel
private theorem pairs1_57 : pairCheck 1 57 = true := by decide +kernel
private theorem pairs1_58 : pairCheck 1 58 = true := by decide +kernel
private theorem pairs1_59 : pairCheck 1 59 = true := by decide +kernel
private theorem pairs1_60 : pairCheck 1 60 = true := by decide +kernel
private theorem pairs1_61 : pairCheck 1 61 = true := by decide +kernel
private theorem pairs1_62 : pairCheck 1 62 = true := by decide +kernel
private theorem pairs1_63 : pairCheck 1 63 = true := by decide +kernel
private theorem pairs1_64 : pairCheck 1 64 = true := by decide +kernel
private theorem pairs1_65 : pairCheck 1 65 = true := by decide +kernel
private theorem pairs1_66 : pairCheck 1 66 = true := by decide +kernel
private theorem pairs1_67 : pairCheck 1 67 = true := by decide +kernel
private theorem pairs1_68 : pairCheck 1 68 = true := by decide +kernel
private theorem pairs1_69 : pairCheck 1 69 = true := by decide +kernel
private theorem pairs1_70 : pairCheck 1 70 = true := by decide +kernel
private theorem pairs1_71 : pairCheck 1 71 = true := by decide +kernel
private theorem pairs1_72 : pairCheck 1 72 = true := by decide +kernel
private theorem pairs1_73 : pairCheck 1 73 = true := by decide +kernel
private theorem pairs1_74 : pairCheck 1 74 = true := by decide +kernel
private theorem pairs1_75 : pairCheck 1 75 = true := by decide +kernel

theorem checkedPairs (s : Stage) (f : FaceId) : pairCheck s f = true := by
  fin_cases s
  · fin_cases f
    · exact pairs0_0
    · exact pairs0_1
    · exact pairs0_2
    · exact pairs0_3
    · exact pairs0_4
    · exact pairs0_5
    · exact pairs0_6
    · exact pairs0_7
    · exact pairs0_8
    · exact pairs0_9
    · exact pairs0_10
    · exact pairs0_11
    · exact pairs0_12
    · exact pairs0_13
    · exact pairs0_14
    · exact pairs0_15
    · exact pairs0_16
    · exact pairs0_17
    · exact pairs0_18
    · exact pairs0_19
    · exact pairs0_20
    · exact pairs0_21
    · exact pairs0_22
    · exact pairs0_23
    · exact pairs0_24
    · exact pairs0_25
    · exact pairs0_26
    · exact pairs0_27
    · exact pairs0_28
    · exact pairs0_29
    · exact pairs0_30
    · exact pairs0_31
    · exact pairs0_32
    · exact pairs0_33
    · exact pairs0_34
    · exact pairs0_35
    · exact pairs0_36
    · exact pairs0_37
    · exact pairs0_38
    · exact pairs0_39
    · exact pairs0_40
    · exact pairs0_41
    · exact pairs0_42
    · exact pairs0_43
    · exact pairs0_44
    · exact pairs0_45
    · exact pairs0_46
    · exact pairs0_47
    · exact pairs0_48
    · exact pairs0_49
    · exact pairs0_50
    · exact pairs0_51
    · exact pairs0_52
    · exact pairs0_53
    · exact pairs0_54
    · exact pairs0_55
    · exact pairs0_56
    · exact pairs0_57
    · exact pairs0_58
    · exact pairs0_59
    · exact pairs0_60
    · exact pairs0_61
    · exact pairs0_62
    · exact pairs0_63
    · exact pairs0_64
    · exact pairs0_65
    · exact pairs0_66
    · exact pairs0_67
    · exact pairs0_68
    · exact pairs0_69
    · exact pairs0_70
    · exact pairs0_71
    · exact pairs0_72
    · exact pairs0_73
    · exact pairs0_74
    · exact pairs0_75
  · fin_cases f
    · exact pairs1_0
    · exact pairs1_1
    · exact pairs1_2
    · exact pairs1_3
    · exact pairs1_4
    · exact pairs1_5
    · exact pairs1_6
    · exact pairs1_7
    · exact pairs1_8
    · exact pairs1_9
    · exact pairs1_10
    · exact pairs1_11
    · exact pairs1_12
    · exact pairs1_13
    · exact pairs1_14
    · exact pairs1_15
    · exact pairs1_16
    · exact pairs1_17
    · exact pairs1_18
    · exact pairs1_19
    · exact pairs1_20
    · exact pairs1_21
    · exact pairs1_22
    · exact pairs1_23
    · exact pairs1_24
    · exact pairs1_25
    · exact pairs1_26
    · exact pairs1_27
    · exact pairs1_28
    · exact pairs1_29
    · exact pairs1_30
    · exact pairs1_31
    · exact pairs1_32
    · exact pairs1_33
    · exact pairs1_34
    · exact pairs1_35
    · exact pairs1_36
    · exact pairs1_37
    · exact pairs1_38
    · exact pairs1_39
    · exact pairs1_40
    · exact pairs1_41
    · exact pairs1_42
    · exact pairs1_43
    · exact pairs1_44
    · exact pairs1_45
    · exact pairs1_46
    · exact pairs1_47
    · exact pairs1_48
    · exact pairs1_49
    · exact pairs1_50
    · exact pairs1_51
    · exact pairs1_52
    · exact pairs1_53
    · exact pairs1_54
    · exact pairs1_55
    · exact pairs1_56
    · exact pairs1_57
    · exact pairs1_58
    · exact pairs1_59
    · exact pairs1_60
    · exact pairs1_61
    · exact pairs1_62
    · exact pairs1_63
    · exact pairs1_64
    · exact pairs1_65
    · exact pairs1_66
    · exact pairs1_67
    · exact pairs1_68
    · exact pairs1_69
    · exact pairs1_70
    · exact pairs1_71
    · exact pairs1_72
    · exact pairs1_73
    · exact pairs1_74
    · exact pairs1_75

def supplierWord : Stage → OccId → ℕ :=
  ![![692616186770, 727248539410, 63293584, 288171953332179782164, 554103556499, 588738005395, 16990451783830552, 46500112, 10780273208036118, 42208278, 59166621, 59148446, 57051795, 1038891782047, 1004263622929, 657986064029, 657986064029, 692616186770, 727248539410, 63293584, 83672501452540299796, 554103556499, 588738005395, 16990451783830552, 46500112, 10780267302456086, 42208278, 59163805, 59148446, 57051795, 1038891779209, 1004263622929, 657986064029, 42208278, 692588923794, 727248539410, 63293584, 83672501452540299796, 554076293523, 588738005395, 16990451756567576, 46500112, 10780267275193110, 59163805, 59148446, 57051795, 1038891779209, 1004263622929, 39945750, 657954261782, 657948315293, 42205846, 692588923794, 727248539410, 63293584, 83662367734863579668, 554076293523, 588738005395, 16990451756270341, 46500112, 59163805, 59148446, 57051795, 1038891779209, 1004263622929, 39945750, 657954261782, 657948315293, 42205846, 15275006670195091, 692588923794, 484851322642, 63293584, 83662306160333261332, 554076178835, 16990451756270341, 46500112, 29803677, 29788318, 1038891779209, 1004263622929, 39945750, 657954261782, 657948315293, 42205846, 15275006670195091, 692588923794, 484851322642, 63293584, 83662306160333261332, 554076178835, 16990451756270341, 46500112, 29803677, 29788318, 1038891779209, 1004263622929, 39945750, 657954261782, 657948315293, 42205846, 15275006670195091, 692588923794, 484851322642, 63293584, 83662306160333261332, 554076178835, 16990451756270341, 46500112, 29803677, 29788318, 1038891779209, 1004263622929, 39945750, 657954261782, 657948315293, 554076178835, 23331478, 15275006651320723, 380935359378, 484851322642, 63293584, 83662306160333260171, 16990451756270341, 46500112, 29803677, 29788318, 1038891779209, 1004263622929, 206706017675, 18908942, 18972800, 99862, 68738435862, 69000924829, 554076176384, 23331478, 15275006651023488, 380935359378, 484851322642, 63293584, 16990451756270341, 46500112, 29803677, 29788318, 1038891779209, 1004263622929, 206706017675, 18908942, 18972800, 99862, 68738435862, 69000924829, 554076176384, 23331478, 15275006651023488, 269579963702643542032, 380935358351, 484851320719, 8510743204954885, 29803677, 29788303, 519469171849, 206706017675, 18908942, 18972800, 99862, 68738435862, 519469171849, 69000922120, 554076176384, 23331478, 15275006651023488, 74375941453896763408, 380935358351, 484851320719, 8510737567810309, 29803656, 29788303, 206706017675, 18908942, 18972800, 99862, 68738435862, 519469171849, 69000922120, 554076176384, 23331478, 15275006651023488, 74375941453896763408, 380935358351, 484851320719, 8510737567810309, 29803656, 29788303, 206706017675, 18908942, 18972800, 99862, 68738435862, 519469171849, 69000922120, 554076176384, 23331478, 15275006651023488, 74375941453896763408, 380935358351, 484851320719, 8510737567810309, 29803656, 29788303, 206706017675, 18908942, 18972800, 31524357, 519439434502, 99843, 68738433540, 519431423113, 69000922120, 554076176384, 23331459, 15275006651023488, 74365807736220043280, 380935358351, 484851320719, 29803656, 29788303, 206706017675, 18908942, 18972800, 31524357, 519439434502, 99843, 68738433540, 519431423113, 69000922120, 554076176384, 23331459, 7943360048514959, 7375977678127232, 74365746162495080464, 380935292815, 29574280, 206706017675, 18908942, 18972800, 31524357, 519439434502, 99843, 68738433540, 29574280, 519431111817, 69000610824, 554076176384, 23331459, 7943354948241295, 7375972577853568, 74365746162495080464, 380935292815, 206706017675, 18908942, 18972800, 31524357, 519439434502, 99843, 68738433540, 29574280, 519431111817, 69000610824, 380935292815, 346307133440, 23233155, 7943354935658383, 7375972577853568, 74365746162495079690, 1592999483437, 114120109, 116135467, 1489115126195, 116136497, 116119211, 97180207, 1766146792375, 1731518633774, 107780271, 113973559, 111876526, 1661446478130, 97178287, 107778607, 1592972220461, 114120109, 116135467, 1489087863219, 116134564, 116119211, 1766115335095, 1731487176494, 113973559, 111876526, 1661446478130, 97178287, 107778607, 1592972220461, 114120109, 116135467, 1489087863219, 116134564, 116119211, 1766115335095, 1731487176494, 113973559, 111876526, 1661446478130, 97178287, 107778607, 111876526, 1592972220461, 84759981, 116135467, 1489087633843, 116134564, 116119211, 1766115335095, 1731486947118, 84613431, 1661446478130, 1489087631649, 105419808, 105468064, 67818159, 72127023, 111874208, 1108177786925, 84759981, 116135467, 116134564, 116119211, 1177167944631, 84613431, 1661446478130, 1489087631649, 105419808, 105468064, 67818159, 72127023, 111874208, 1454482593195, 1419854567730, 1108177786025, 84759977, 88756900, 1177167942954, 84613418, 1489087631649, 105419808, 105468064, 88756900, 67818147, 72127011, 111874208, 1454457427371, 1419829401906, 1108177786025, 84759977, 1177167942954, 84613418, 1489087631649, 105419808, 105468064, 88756900, 67818147, 72127011, 111874208, 1454457427371, 1419829401906, 1108177786025, 84759977, 1177167942954, 84613418, 1489087631649, 105419808, 105468064, 88756900, 67818147, 72127011, 84530601, 84515114, 82415776, 1454457329067, 1419829172530, 1108177687721, 1177167713578, 2216340463935, 143711935, 145792829, 128934468, 143711938, 145744061, 2354853159621, 2320224985152, 139452867, 128933177, 141532472, 141581496, 1939315073343, 120643263, 145792829, 122740418, 145744061, 2008302985925, 139452867, 128933177, 141532472, 141581496, 1939315073343, 120643263, 145792829, 122740418, 145744061, 2008302985925, 139452867, 128933177, 141532472, 141581496, 1939315073343, 120643263, 145792829, 122740418, 145744061, 2008302985925, 139452867, 128933177, 141532472, 141581496, 2077827767997, 124707267, 1939315072443, 120643259, 122740411, 2008302984764, 156394567, 158491718, 158507974, 158507974, 158491718, 156394567],
    ![232397101618524620945, 11954825422211088, 1038893729808, 4721473561033207064103444, 9078124509972883, 588738005395, 16990451783830552, 46500112, 288169112022592883865, 554093087768, 935019892639, 900391733393, 57051795, 17021476750741407, 16454094392953105, 223101135394548698394, 223101135394548698394, 232397101618524620945, 11954825422211088, 1038893729808, 1370751627252382979918356, 9078124509972883, 588738005395, 16990451783830552, 46500112, 83669660142953401497, 554093087768, 935019889801, 900391733393, 57051795, 17021476750378121, 16454094392953105, 223101135394548698394, 554093087768, 111556516416919472273, 11954825422211088, 1038893729808, 1370751627252382979918356, 9078121020311955, 588738005395, 16990451756567576, 46500112, 83669660142953399820, 935019889801, 900391733393, 57051795, 17021476750378121, 16454094392953105, 207809250828, 5106790750570902, 55783402038480031002, 554093085317, 111556516416919472273, 11954825422211088, 1038893729808, 1370750330136520359741972, 9078121020311955, 588738005395, 16990451756270341, 46500112, 935019889801, 900391733393, 57051795, 17021476750378121, 16454094392953105, 207809250828, 5106790750570902, 55783402038480031002, 554093085317, 15275006670195091, 111556516416919472273, 8014175733581840, 1038893729808, 1370750322254980478994964, 9078121005631891, 16990451756270341, 46500112, 934990529673, 900362373265, 17021476750378121, 16454094392953105, 207809250828, 5106790750570902, 55783402038480031002, 554093085317, 15275006670195091, 111556516416919472273, 8014175733581840, 1038893729808, 1370750322254980478994964, 9078121005631891, 16990451756270341, 46500112, 934990529673, 900362373265, 17021476750378121, 16454094392953105, 207809250828, 5106790750570902, 55783402038480031002, 554093085317, 15275006670195091, 111556516416919472273, 8014175733581840, 1038893729808, 1370750322254980478994964, 9078121005631891, 16990451756270341, 46500112, 934990529673, 900362373265, 17021476750378121, 16454094392953105, 207809250828, 5106790750570902, 55783402038480031002, 9078121005631891, 554074210949, 15275006651320723, 111551449558082160785, 8014175733581840, 1038893729808, 1370750322254980478846347, 16990451756270341, 46500112, 934990529673, 900362373265, 17021476750378121, 16454094392953105, 3386565904745867, 18908942, 311666163712, 207769404940, 5106206635016214, 55773831305118567706, 9078121005318144, 554074210949, 15275006651023488, 111551449558082160785, 8014175733581840, 1038893729808, 16990451756270341, 46500112, 934990529673, 900362373265, 17021476750378121, 16454094392953105, 3386565904745867, 18908942, 311666163712, 207769404940, 5106206635016214, 55773831305118567706, 9078121005318144, 554074210949, 15275006651023488, 4416862331456969131690000, 111551414372904716433, 7948205035866128, 8510743204954885, 934990529673, 900362127505, 8510741355316361, 3386565904745867, 18908942, 311666163712, 207769404940, 5106206635016214, 8510741355316361, 55773738940504345882, 9078121005318144, 554074210949, 15275006651023488, 1218445940120727960422416, 111551414372904716433, 7948205035866128, 8510737567810309, 934990185609, 900362127505, 3386565904745867, 18908942, 311666163712, 207769404940, 5106206635016214, 8510741355316361, 55773738940504345882, 9078121005318144, 554074210949, 15275006651023488, 1218445940120727960422416, 111551414372904716433, 7948205035866128, 8510737567810309, 934990185609, 900362127505, 3386565904745867, 18908942, 311666163712, 207769404940, 5106206635016214, 8510741355316361, 55773738940504345882, 9078121005318144, 554074210949, 15275006651023488, 1218445940120727960422416, 111551414372904716433, 7948205035866128, 8510737567810309, 934990185609, 900362127505, 3386565904745867, 18908942, 311666163712, 31524357, 519439434502, 207769093644, 5106201803177988, 8510736523478153, 55773738940504345882, 9078121005318144, 554073899653, 15275006651023488, 1218444643004865340246032, 111551414372904716433, 7948205035866128, 934990185609, 900362127505, 3386565904745867, 18908942, 311666163712, 31524357, 519439434502, 207769093644, 5106201803177988, 8510736523478153, 55773738940504345882, 9078121005318144, 554073899653, 241689118158348339216, 7375977678127232, 1218444635123428545005584, 111551414372904715917, 450195752073, 3386565904745867, 18908942, 311666163712, 31524357, 519439434502, 207769093644, 5106201803177988, 450195752073, 8510736483632265, 55773738940504343431, 9078121005318144, 554073899653, 65075955171386968080, 7375972577853568, 1218444635123428545005584, 111551414372904715917, 3386565904745867, 18908942, 311666163712, 31524357, 519439434502, 207769093644, 5106201803177988, 450195752073, 8510736483632265, 55773738940504343431, 111551414372904715917, 5673826847293440, 346304856709, 65075955171386967306, 7375972577853568, 1218444635123428544906506, 455502160310557169196, 1835407201707, 1904650950059, 24397454733269427, 116136497, 116119211, 1489108720180, 483391294913821661877, 28369132056188718, 1731516422321, 1523753802034, 111876526, 27221068773890354, 1489108718245, 1731516420644, 334661575108952020524, 1835407201707, 1904650950059, 24397451243608499, 116134564, 116119211, 343959850450431105717, 28369128029656878, 1523753802034, 111876526, 27221068773890354, 1489108718245, 1731516420644, 334661575108952020524, 1835407201707, 1904650950059, 24397451243608499, 116134564, 116119211, 343959850450431105717, 28369128029656878, 1523753802034, 111876526, 27221068773890354, 1489108718245, 1731516420644, 111876526, 334661575108952020524, 1835377841579, 1904650950059, 24397451214248371, 116134564, 116119211, 343959850450431105717, 28369128000296750, 1523724441906, 27221068773890354, 24397451213967649, 105419808, 1731486830624, 1489079358117, 1731480769060, 111874208, 334653693328538424876, 1835377841579, 1904650950059, 116134564, 116119211, 343950279717069642421, 1523724441906, 27221068773890354, 24397451213967649, 105419808, 1731486830624, 1489079358117, 1731480769060, 111874208, 23830071815624107, 23262689474943282, 334653662541139039788, 1835377776043, 88756900, 343950222538975124149, 1523724228914, 24397451213967649, 105419808, 1731486830624, 88756900, 1489079161509, 1731480572452, 111874208, 23830068594398635, 23262686253717810, 334653662541139039788, 1835377776043, 343950222538975124149, 1523724228914, 24397451213967649, 105419808, 1731486830624, 88756900, 1489079161509, 1731480572452, 111874208, 23830068594398635, 23262686253717810, 334653662541139039788, 1835377776043, 343950222538975124149, 1523724228914, 24397451213967649, 105419808, 1731486830624, 88756900, 1489079161509, 1731480572452, 1350583342507, 1315955185970, 82415776, 23830068581815723, 23262686224357682, 334653662541139039014, 343950222538975122343, 36321319055253310, 2320231292605, 145792829, 128934468, 2320231341757, 145744061, 36879975110910533, 2320224985152, 139452867, 128933177, 141532472, 141581496, 31817719411105598, 2320208223933, 145792829, 2320210370237, 145744061, 36879631513525445, 139452867, 128933177, 141532472, 141581496, 31817719411105598, 2320208223933, 145792829, 2320210370237, 145744061, 36879631513525445, 139452867, 128933177, 141532472, 141581496, 31817719411105598, 2320208223933, 145792829, 2320210370237, 145744061, 36879631513525445, 139452867, 128933177, 141532472, 141581496, 2077827767997, 124707267, 31786933085462334, 2320208158397, 2320210255549, 36879629097606332, 2562639143879, 2597267317574, 158507974, 158507974, 2597267317574, 2562639143879]]

def edgeSupplier (s : Stage) (o : OccId) (n : ℕ) : FaceId :=
  ⟨(supplierWord s o / 128^n)%128%76,Nat.mod_lt _ (by decide +kernel)⟩

def supplyCheck (s : Stage) (o : OccId) : Bool :=
  (List.range (edgesAt s (occurrence o).2).length).all fun n =>
    let g := edgeSupplier s o n
    decide (IsFaceAt (occurrence o).1 g ∧ g ≠ (occurrence o).2) &&
      (squaresAt s g).any fun u =>
        decide (smallCellInside (nthOr 0 (edgesAt s (occurrence o).2) n) u)

def chunkIndex (k : Fin 32) (r : Fin 14) : OccId := ⟨14*k.val+r.val,by omega⟩

def supplyChunk (s : Stage) (k : Fin 32) : Bool :=
  (List.finRange 14).all fun r => supplyCheck s (chunkIndex k r)

private theorem supplies0_0 : supplyChunk 0 0 = true := by decide +kernel
private theorem supplies0_1 : supplyChunk 0 1 = true := by decide +kernel
private theorem supplies0_2 : supplyChunk 0 2 = true := by decide +kernel
private theorem supplies0_3 : supplyChunk 0 3 = true := by decide +kernel
private theorem supplies0_4 : supplyChunk 0 4 = true := by decide +kernel
private theorem supplies0_5 : supplyChunk 0 5 = true := by decide +kernel
private theorem supplies0_6 : supplyChunk 0 6 = true := by decide +kernel
private theorem supplies0_7 : supplyChunk 0 7 = true := by decide +kernel
private theorem supplies0_8 : supplyChunk 0 8 = true := by decide +kernel
private theorem supplies0_9 : supplyChunk 0 9 = true := by decide +kernel
private theorem supplies0_10 : supplyChunk 0 10 = true := by decide +kernel
private theorem supplies0_11 : supplyChunk 0 11 = true := by decide +kernel
private theorem supplies0_12 : supplyChunk 0 12 = true := by decide +kernel
private theorem supplies0_13 : supplyChunk 0 13 = true := by decide +kernel
private theorem supplies0_14 : supplyChunk 0 14 = true := by decide +kernel
private theorem supplies0_15 : supplyChunk 0 15 = true := by decide +kernel
private theorem supplies0_16 : supplyChunk 0 16 = true := by decide +kernel
private theorem supplies0_17 : supplyChunk 0 17 = true := by decide +kernel
private theorem supplies0_18 : supplyChunk 0 18 = true := by decide +kernel
private theorem supplies0_19 : supplyChunk 0 19 = true := by decide +kernel
private theorem supplies0_20 : supplyChunk 0 20 = true := by decide +kernel
private theorem supplies0_21 : supplyChunk 0 21 = true := by decide +kernel
private theorem supplies0_22 : supplyChunk 0 22 = true := by decide +kernel
private theorem supplies0_23 : supplyChunk 0 23 = true := by decide +kernel
private theorem supplies0_24 : supplyChunk 0 24 = true := by decide +kernel
private theorem supplies0_25 : supplyChunk 0 25 = true := by decide +kernel
private theorem supplies0_26 : supplyChunk 0 26 = true := by decide +kernel
private theorem supplies0_27 : supplyChunk 0 27 = true := by decide +kernel
private theorem supplies0_28 : supplyChunk 0 28 = true := by decide +kernel
private theorem supplies0_29 : supplyChunk 0 29 = true := by decide +kernel
private theorem supplies0_30 : supplyChunk 0 30 = true := by decide +kernel
private theorem supplies0_31 : supplyChunk 0 31 = true := by decide +kernel
private theorem supplies1_0 : supplyChunk 1 0 = true := by decide +kernel
private theorem supplies1_1 : supplyChunk 1 1 = true := by decide +kernel
private theorem supplies1_2 : supplyChunk 1 2 = true := by decide +kernel
private theorem supplies1_3 : supplyChunk 1 3 = true := by decide +kernel
private theorem supplies1_4 : supplyChunk 1 4 = true := by decide +kernel
private theorem supplies1_5 : supplyChunk 1 5 = true := by decide +kernel
private theorem supplies1_6 : supplyChunk 1 6 = true := by decide +kernel
private theorem supplies1_7 : supplyChunk 1 7 = true := by decide +kernel
private theorem supplies1_8 : supplyChunk 1 8 = true := by decide +kernel
private theorem supplies1_9 : supplyChunk 1 9 = true := by decide +kernel
private theorem supplies1_10 : supplyChunk 1 10 = true := by decide +kernel
private theorem supplies1_11 : supplyChunk 1 11 = true := by decide +kernel
private theorem supplies1_12 : supplyChunk 1 12 = true := by decide +kernel
private theorem supplies1_13 : supplyChunk 1 13 = true := by decide +kernel
private theorem supplies1_14 : supplyChunk 1 14 = true := by decide +kernel
private theorem supplies1_15 : supplyChunk 1 15 = true := by decide +kernel
private theorem supplies1_16 : supplyChunk 1 16 = true := by decide +kernel
private theorem supplies1_17 : supplyChunk 1 17 = true := by decide +kernel
private theorem supplies1_18 : supplyChunk 1 18 = true := by decide +kernel
private theorem supplies1_19 : supplyChunk 1 19 = true := by decide +kernel
private theorem supplies1_20 : supplyChunk 1 20 = true := by decide +kernel
private theorem supplies1_21 : supplyChunk 1 21 = true := by decide +kernel
private theorem supplies1_22 : supplyChunk 1 22 = true := by decide +kernel
private theorem supplies1_23 : supplyChunk 1 23 = true := by decide +kernel
private theorem supplies1_24 : supplyChunk 1 24 = true := by decide +kernel
private theorem supplies1_25 : supplyChunk 1 25 = true := by decide +kernel
private theorem supplies1_26 : supplyChunk 1 26 = true := by decide +kernel
private theorem supplies1_27 : supplyChunk 1 27 = true := by decide +kernel
private theorem supplies1_28 : supplyChunk 1 28 = true := by decide +kernel
private theorem supplies1_29 : supplyChunk 1 29 = true := by decide +kernel
private theorem supplies1_30 : supplyChunk 1 30 = true := by decide +kernel
private theorem supplies1_31 : supplyChunk 1 31 = true := by decide +kernel

theorem checkedSupplyChunk (s : Stage) (k : Fin 32) : supplyChunk s k = true := by
  fin_cases s
  · fin_cases k
    · exact supplies0_0
    · exact supplies0_1
    · exact supplies0_2
    · exact supplies0_3
    · exact supplies0_4
    · exact supplies0_5
    · exact supplies0_6
    · exact supplies0_7
    · exact supplies0_8
    · exact supplies0_9
    · exact supplies0_10
    · exact supplies0_11
    · exact supplies0_12
    · exact supplies0_13
    · exact supplies0_14
    · exact supplies0_15
    · exact supplies0_16
    · exact supplies0_17
    · exact supplies0_18
    · exact supplies0_19
    · exact supplies0_20
    · exact supplies0_21
    · exact supplies0_22
    · exact supplies0_23
    · exact supplies0_24
    · exact supplies0_25
    · exact supplies0_26
    · exact supplies0_27
    · exact supplies0_28
    · exact supplies0_29
    · exact supplies0_30
    · exact supplies0_31
  · fin_cases k
    · exact supplies1_0
    · exact supplies1_1
    · exact supplies1_2
    · exact supplies1_3
    · exact supplies1_4
    · exact supplies1_5
    · exact supplies1_6
    · exact supplies1_7
    · exact supplies1_8
    · exact supplies1_9
    · exact supplies1_10
    · exact supplies1_11
    · exact supplies1_12
    · exact supplies1_13
    · exact supplies1_14
    · exact supplies1_15
    · exact supplies1_16
    · exact supplies1_17
    · exact supplies1_18
    · exact supplies1_19
    · exact supplies1_20
    · exact supplies1_21
    · exact supplies1_22
    · exact supplies1_23
    · exact supplies1_24
    · exact supplies1_25
    · exact supplies1_26
    · exact supplies1_27
    · exact supplies1_28
    · exact supplies1_29
    · exact supplies1_30
    · exact supplies1_31

theorem checkedSupply (s : Stage) (o : OccId) : supplyCheck s o = true := by
  let k : Fin 32 := ⟨o.val/14,by omega⟩
  let r : Fin 14 := ⟨o.val%14,Nat.mod_lt _ (by decide +kernel)⟩
  have he : chunkIndex k r = o := by apply Fin.ext; dsimp [chunkIndex,k,r]; omega
  have h := List.all_eq_true.mp (checkedSupplyChunk s k) r (List.mem_finRange r)
  simpa only [he] using h

theorem clippedCellBounds {u v d : Z4} (hu : subcell d u) (hv : subcell d v) (k : Fin 4) :
    2*max (squareLow u k) (squareLow v k) ≤ d k ∧
      d k ≤ 2*min (squareHigh u k) (squareHigh v k) := by
  have a : 2*squareLow u k ≤ d k ∧ d k ≤ 2*squareHigh u k := hu k
  have b : 2*squareLow v k ≤ d k ∧ d k ≤ 2*squareHigh v k := hv k
  constructor
  · rcases le_total (squareLow u k) (squareLow v k) with h | h
    · simpa [max_eq_right h] using b.1
    · simpa [max_eq_left h] using a.1
  · rcases le_total (squareHigh u k) (squareHigh v k) with h | h
    · simpa [min_eq_left h] using a.2
    · simpa [min_eq_right h] using b.2

theorem cellPairApart_sound {u v d : Z4} (h : cellPairApart u v)
    (hu : subcell d u) (hv : subcell d v) : False := by
  obtain ⟨k,hk⟩ := h
  have a := clippedCellBounds hu hv k
  omega

theorem cellPairUnder_sound {u v e d : Z4} (h : cellPairUnder u v e)
    (hu : subcell d u) (hv : subcell d v) : subcell d e := by
  intro k
  have a := clippedCellBounds hu hv k
  have b := h k
  change 2*squareLow e k ≤ d k ∧ d k ≤ 2*squareHigh e k
  constructor <;> omega

theorem edge_degree (s : Stage) (f : FaceId) {e : Z4} (he : e ∈ edgesAt s f) : degree e=1 := by
  have h := List.all_eq_true.mp (checkedEdges s f) e he
  exact of_decide_eq_true (bool_and_true h).1

theorem edge_subset_body (s : Stage) (f : FaceId) {e : Z4} (he : e ∈ edgesAt s f) :
    closedCell e ⊆ bodyAt s f := by
  intro x hx
  have h := List.all_eq_true.mp (checkedEdges s f) e he
  obtain ⟨u,hu,hsmall⟩ := List.any_eq_true.mp (bool_and_true h).2
  rw [bodyAt_eq_squares]
  exact mem_iUnion₂.mpr ⟨u,hu,(mem_closedCell x u).mpr
    (smallCell_trans (of_decide_eq_true hsmall) ((mem_closedCell x e).mp hx))⟩

theorem pair_inter_subset_rim (s : Stage) (c : Context) (f g : FaceId)
    (hf : IsFaceAt c f) (hg : IsFaceAt c g) (hne : f ≠ g) :
    bodyAt s f ∩ bodyAt s g ⊆ rimAt s f := by
  intro x hx
  obtain ⟨u,hu,hxu⟩ := mem_iUnion₂.mp ((bodyAt_eq_squares s f).subset hx.1)
  obtain ⟨v,hv,hxv⟩ := mem_iUnion₂.mp ((bodyAt_eq_squares s g).subset hx.2)
  have hng : g ∈ neighbors f := checkedContext c f g hf hg hne
  have h := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (checkedPairs s f) g hng) u hu) v hv
  have au := (mem_closedCell x u).mp hxu
  have av := (mem_closedCell x v).mp hxv
  rcases bool_or_true h with ha | he
  · exact (cellPairApart_sound (of_decide_eq_true ha) au av).elim
  · obtain ⟨e,he,good⟩ := List.any_eq_true.mp he
    exact mem_iUnion₂.mpr ⟨e,he,(mem_closedCell x e).mpr
      (cellPairUnder_sound (of_decide_eq_true good) au av)⟩

theorem edge_other_face_at_occurrence (s : Stage) (o : OccId) {e : Z4}
    (he : e ∈ edgesAt s (occurrence o).2) :
    ∃ g : FaceId, IsFaceAt (occurrence o).1 g ∧ g ≠ (occurrence o).2 ∧
      closedCell e ⊆ bodyAt s g := by
  obtain ⟨n,hn,hen⟩ := index_of_mem (0 : Z4) (edgesAt s (occurrence o).2) he
  have hh := List.all_eq_true.mp (checkedSupply s o) n (List.mem_range.mpr hn)
  obtain ⟨hreg,hsmall⟩ := bool_and_true hh
  obtain ⟨hg,hne⟩ := of_decide_eq_true hreg
  obtain ⟨u,hu,hsmall⟩ := List.any_eq_true.mp hsmall
  have hsmall : smallCellInside e u := by
    rw [hen] at hsmall
    exact of_decide_eq_true hsmall
  refine ⟨edgeSupplier s o n,hg,hne,?_⟩
  intro x hx
  rw [bodyAt_eq_squares]
  exact mem_iUnion₂.mpr ⟨u,hu,(mem_closedCell x u).mpr
    (smallCell_trans hsmall ((mem_closedCell x e).mp hx))⟩

theorem edge_other_face (s : Stage) (c : Context) (f : FaceId) (hf : IsFaceAt c f)
    {e : Z4} (he : e ∈ edgesAt s f) :
    ∃ g : FaceId, IsFaceAt c g ∧ g ≠ f ∧ closedCell e ⊆ bodyAt s g := by
  have hreg := (registered_iff c f).mp hf
  have he' : e ∈ edgesAt s (occurrence (registered c f)).2 := by simpa only [hreg] using he
  simpa only [hreg] using edge_other_face_at_occurrence s (registered c f) he'

theorem rim_eq_inter_other_faces (s : Stage) (c : Context) (f : FaceId) (hf : IsFaceAt c f) :
    rimAt s f = bodyAt s f ∩ ⋃ g ∈ {g | IsFaceAt c g ∧ g ≠ f}, bodyAt s g := by
  ext x
  constructor
  · intro hx
    obtain ⟨e,he,hxe⟩ := mem_iUnion₂.mp hx
    obtain ⟨g,hg,hne,hsub⟩ := edge_other_face s c f hf he
    exact ⟨edge_subset_body s f he hxe,mem_iUnion₂.mpr ⟨g,⟨hg,hne⟩,hsub hxe⟩⟩
  · rintro ⟨hxf,hx⟩
    obtain ⟨g,⟨hg,hne⟩,hxg⟩ := mem_iUnion₂.mp hx
    exact pair_inter_subset_rim s c f g hf hg hne.symm ⟨hxf,hxg⟩

end RauzyN4.BingBothStageFaceEdgeData
