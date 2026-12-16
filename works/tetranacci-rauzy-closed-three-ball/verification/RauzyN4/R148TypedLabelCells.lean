import RauzyN4.R148ActualLabelBinding
import RauzyN4.R148CertifiedPhysicalRims
import RauzyN4.R148ActualWholeMacroEdges

/-! Every actual occurring label at both stages is assigned its physical
point, whole triple edge, registered pair disk, or parent solid. -/
noncomputable section
open Set
namespace RauzyN4.R148TypedLabelCells
open Coloured R148SteppedSurfaceProjection R148LiteralMacroVertexOracle
open R148LiteralMaskSemantics R148CubicalCellSemantics R148CubicalAtomPaths
open R148ActualLabelBinding R148GlobalLabelContext R148CompleteLabelData
open R148CompleteMacroContexts R148MarkedNeighbourParents R148WholeMacroFaces R148FaceBoundaryWitnessData
open BingActualCubicalCells BingBothStageFaceEdgeData BingBothStagePhysicalFaceRims
set_option autoImplicit false
set_option maxRecDepth 96000
set_option maxHeartbeats 24000000

inductive Kind
  | vertex
  | edge (e : R148ActualWholeMacroEdges.EdgeId)
  | face (f : FaceId)
  | solid
deriving DecidableEq
deriving instance DecidableEq for Entry

def kinds : Context → List Kind := ![
  [.vertex,.vertex,.solid,.face 16,.edge 62,.vertex,.vertex,.edge 63,.vertex,.edge 64,.vertex,.vertex,.edge 65,.edge 66,.face 17,.edge 67,.vertex,.edge 68,.vertex,.edge 69,.vertex,.edge 70,.face 18,.vertex,.edge 71,.edge 72,.face 19,.edge 73,.vertex,.edge 74,.vertex,.edge 75,.vertex,.vertex,.edge 76,.edge 77,.face 20,.edge 78,.edge 79,.face 21,.edge 80,.face 22,.edge 81,.edge 82,.vertex,.edge 83,.edge 84,.vertex,.edge 85,.face 23,.face 24,.edge 86,.edge 87,.face 25,.face 26,.edge 88,.vertex,.vertex,.edge 89,.edge 90,.vertex,.edge 91,.face 27,.edge 92,.edge 93,.face 28,.face 29,.edge 94,.edge 95,.face 30,.face 31],
  [.vertex,.face 9,.edge 32,.vertex,.vertex,.edge 33,.edge 34,.vertex,.edge 35,.vertex,.solid,.face 16,.edge 62,.vertex,.vertex,.edge 63,.vertex,.edge 64,.vertex,.vertex,.edge 65,.edge 66,.face 17,.edge 67,.vertex,.edge 68,.vertex,.edge 69,.vertex,.edge 70,.face 18,.vertex,.edge 71,.edge 72,.face 19,.edge 73,.vertex,.edge 74,.vertex,.edge 75,.edge 76,.face 20,.edge 78,.edge 79,.face 21,.edge 80,.face 22,.edge 81,.edge 82,.vertex,.edge 83,.edge 84,.vertex,.edge 85,.face 23,.face 24,.edge 86,.face 25,.face 26,.edge 88,.vertex,.vertex,.edge 89,.edge 90,.face 27,.edge 92,.edge 93,.face 28,.face 29,.edge 94,.face 30],
  [.vertex,.face 9,.edge 32,.vertex,.vertex,.edge 33,.edge 34,.vertex,.edge 35,.vertex,.face 12,.edge 44,.vertex,.vertex,.edge 45,.edge 46,.vertex,.edge 47,.solid,.face 16,.edge 62,.vertex,.vertex,.edge 63,.vertex,.edge 64,.edge 65,.face 17,.edge 67,.vertex,.edge 68,.vertex,.edge 69,.vertex,.edge 70,.face 18,.vertex,.edge 71,.edge 72,.face 19,.edge 73,.vertex,.edge 74,.vertex,.edge 75,.edge 76,.face 20,.edge 78,.face 21,.edge 80,.face 22,.edge 81,.edge 82,.edge 84,.vertex,.edge 85,.face 23,.face 24,.face 26,.edge 88,.vertex,.vertex,.edge 89,.edge 90,.face 27,.edge 92,.edge 93,.face 28,.face 29,.edge 94,.face 30],
  [.vertex,.edge 17,.vertex,.vertex,.edge 18,.vertex,.face 5,.edge 19,.edge 20,.vertex,.edge 21,.vertex,.face 6,.edge 22,.edge 23,.face 9,.edge 32,.vertex,.edge 34,.vertex,.edge 35,.face 12,.edge 44,.vertex,.vertex,.edge 45,.edge 46,.solid,.face 16,.edge 62,.vertex,.vertex,.edge 63,.vertex,.edge 64,.edge 65,.face 17,.edge 67,.vertex,.edge 68,.vertex,.edge 69,.vertex,.edge 70,.face 18,.vertex,.edge 71,.edge 72,.face 19,.edge 73,.vertex,.edge 74,.vertex,.edge 76,.face 20,.edge 78,.face 21,.edge 80,.face 22,.edge 81,.edge 84,.vertex,.edge 85,.face 23,.face 26,.edge 88,.vertex,.vertex,.edge 89,.edge 90,.face 27,.edge 92,.edge 93,.face 28,.face 29,.edge 94,.face 30],
  [.vertex,.edge 17,.vertex,.vertex,.edge 18,.vertex,.face 5,.edge 19,.edge 20,.vertex,.edge 21,.vertex,.face 6,.edge 22,.edge 23,.vertex,.face 9,.edge 32,.edge 34,.vertex,.edge 35,.face 12,.edge 44,.vertex,.vertex,.edge 45,.edge 46,.vertex,.vertex,.face 14,.edge 52,.edge 53,.vertex,.edge 54,.edge 55,.vertex,.edge 56,.solid,.face 16,.edge 62,.vertex,.edge 63,.vertex,.edge 64,.edge 65,.face 17,.edge 67,.vertex,.edge 69,.vertex,.edge 70,.face 18,.vertex,.edge 71,.edge 72,.face 19,.edge 73,.face 20,.face 22,.edge 81,.edge 84,.vertex,.edge 85,.face 23,.face 26,.edge 88,.vertex,.edge 90,.face 27,.edge 93,.face 29,.edge 94,.face 30],
  [.vertex,.edge 17,.vertex,.vertex,.edge 18,.vertex,.face 5,.edge 19,.edge 20,.vertex,.edge 21,.vertex,.face 6,.edge 22,.edge 23,.vertex,.face 9,.edge 32,.edge 34,.vertex,.edge 35,.face 12,.edge 44,.vertex,.vertex,.edge 45,.edge 46,.vertex,.vertex,.face 14,.edge 52,.edge 53,.vertex,.edge 54,.edge 55,.vertex,.edge 56,.solid,.face 16,.edge 62,.vertex,.edge 63,.vertex,.edge 64,.edge 65,.face 17,.edge 67,.vertex,.edge 69,.vertex,.edge 70,.face 18,.vertex,.edge 71,.edge 72,.face 19,.edge 73,.face 20,.face 22,.edge 81,.edge 84,.vertex,.edge 85,.face 23,.face 26,.edge 88,.vertex,.edge 90,.face 27,.edge 93,.face 29,.edge 94,.face 30],
  [.vertex,.edge 17,.vertex,.vertex,.edge 18,.vertex,.face 5,.edge 19,.edge 20,.vertex,.edge 21,.vertex,.face 6,.edge 22,.edge 23,.vertex,.face 9,.edge 32,.edge 34,.vertex,.edge 35,.face 12,.edge 44,.vertex,.vertex,.edge 45,.edge 46,.vertex,.vertex,.face 14,.edge 52,.edge 53,.vertex,.edge 54,.edge 55,.vertex,.edge 56,.solid,.face 16,.edge 62,.vertex,.edge 63,.vertex,.edge 64,.edge 65,.face 17,.edge 67,.vertex,.edge 69,.vertex,.edge 70,.face 18,.vertex,.edge 71,.edge 72,.face 19,.edge 73,.face 20,.face 22,.edge 81,.edge 84,.vertex,.edge 85,.face 23,.vertex,.face 26,.edge 88,.edge 90,.face 27,.edge 93,.face 29,.edge 94,.face 30],
  [.vertex,.edge 17,.vertex,.vertex,.edge 18,.vertex,.face 5,.edge 19,.edge 20,.vertex,.edge 21,.vertex,.face 6,.edge 22,.edge 23,.vertex,.face 9,.edge 32,.edge 34,.vertex,.edge 35,.edge 40,.vertex,.vertex,.edge 41,.vertex,.face 11,.edge 42,.edge 43,.face 12,.edge 44,.vertex,.edge 46,.vertex,.face 14,.edge 52,.edge 53,.edge 55,.vertex,.edge 56,.solid,.face 16,.edge 62,.vertex,.edge 63,.vertex,.edge 65,.face 17,.edge 67,.vertex,.edge 69,.vertex,.edge 70,.face 18,.vertex,.edge 71,.edge 72,.face 19,.face 22,.edge 81,.edge 84,.vertex,.edge 85,.face 23,.vertex,.face 26,.edge 88,.edge 90,.face 27,.edge 93,.face 29,.edge 94,.face 30],
  [.vertex,.vertex,.edge 0,.vertex,.vertex,.edge 1,.edge 2,.vertex,.edge 3,.edge 4,.face 0,.vertex,.edge 5,.vertex,.edge 6,.edge 7,.face 1,.vertex,.edge 8,.edge 9,.face 2,.vertex,.edge 17,.edge 18,.vertex,.face 5,.edge 20,.vertex,.edge 21,.face 6,.edge 23,.face 9,.edge 34,.vertex,.edge 35,.edge 40,.vertex,.vertex,.edge 41,.face 11,.edge 42,.face 12,.edge 44,.vertex,.edge 46,.vertex,.face 14,.edge 52,.edge 55,.vertex,.edge 56,.solid,.face 16,.edge 62,.vertex,.edge 63,.vertex,.edge 65,.face 17,.edge 67,.vertex,.edge 69,.vertex,.edge 70,.face 18,.vertex,.edge 71,.edge 72,.face 22,.edge 81,.edge 84,.vertex,.edge 85,.face 23,.vertex,.face 26,.edge 88,.edge 90,.face 27,.edge 93,.face 29,.edge 94,.face 30],
  [.vertex,.vertex,.edge 0,.vertex,.vertex,.edge 1,.edge 2,.vertex,.edge 3,.edge 4,.face 0,.vertex,.edge 5,.vertex,.edge 6,.edge 7,.face 1,.vertex,.edge 8,.edge 9,.face 2,.vertex,.edge 17,.edge 18,.vertex,.face 5,.edge 20,.vertex,.edge 21,.face 6,.edge 23,.face 9,.edge 34,.vertex,.edge 35,.edge 40,.vertex,.vertex,.edge 41,.face 11,.edge 42,.vertex,.face 12,.edge 44,.edge 46,.vertex,.face 14,.edge 52,.edge 55,.vertex,.edge 56,.face 15,.edge 57,.vertex,.edge 58,.vertex,.edge 59,.vertex,.vertex,.edge 60,.edge 61,.solid,.face 16,.edge 62,.face 17,.edge 69,.face 22,.edge 84,.face 26,.edge 88,.edge 90,.face 27,.face 29],
  [.vertex,.vertex,.edge 0,.vertex,.vertex,.edge 1,.edge 2,.vertex,.edge 3,.edge 4,.face 0,.vertex,.edge 5,.vertex,.edge 6,.edge 7,.face 1,.vertex,.edge 8,.edge 9,.face 2,.vertex,.edge 17,.edge 18,.vertex,.face 5,.edge 20,.vertex,.edge 21,.face 6,.edge 23,.edge 28,.vertex,.edge 29,.vertex,.vertex,.face 8,.edge 30,.edge 31,.face 9,.edge 34,.edge 40,.vertex,.vertex,.edge 41,.face 11,.edge 42,.vertex,.face 12,.edge 44,.edge 46,.vertex,.face 14,.edge 52,.edge 55,.vertex,.edge 56,.face 15,.edge 57,.vertex,.edge 58,.vertex,.edge 59,.edge 60,.solid,.face 16,.edge 62,.face 17,.edge 69,.face 22,.face 26,.edge 88,.face 27],
  [.vertex,.vertex,.vertex,.edge 0,.vertex,.edge 1,.edge 2,.vertex,.edge 3,.edge 4,.face 0,.vertex,.edge 5,.vertex,.edge 6,.edge 7,.face 1,.vertex,.edge 8,.edge 9,.face 2,.vertex,.edge 17,.edge 18,.vertex,.face 5,.edge 20,.vertex,.edge 21,.face 6,.edge 23,.edge 28,.vertex,.edge 29,.vertex,.vertex,.face 8,.edge 30,.edge 31,.face 9,.edge 34,.edge 40,.vertex,.vertex,.edge 41,.face 11,.edge 42,.vertex,.face 12,.edge 44,.edge 46,.vertex,.face 14,.edge 52,.edge 55,.vertex,.edge 56,.face 15,.edge 57,.vertex,.edge 58,.vertex,.edge 59,.edge 60,.solid,.face 16,.edge 62,.face 17,.edge 69,.face 22,.face 26,.edge 88,.face 27],
  [.vertex,.vertex,.vertex,.edge 0,.vertex,.edge 1,.edge 2,.vertex,.edge 3,.edge 4,.face 0,.vertex,.edge 5,.vertex,.edge 6,.edge 7,.face 1,.vertex,.edge 8,.edge 9,.face 2,.vertex,.edge 17,.edge 18,.vertex,.face 5,.edge 20,.vertex,.edge 21,.face 6,.edge 23,.edge 28,.vertex,.edge 29,.vertex,.vertex,.face 8,.edge 30,.edge 31,.face 9,.edge 34,.edge 40,.vertex,.vertex,.edge 41,.face 11,.edge 42,.vertex,.face 12,.edge 44,.edge 46,.vertex,.face 14,.edge 52,.edge 55,.vertex,.edge 56,.face 15,.edge 57,.vertex,.edge 58,.vertex,.edge 59,.edge 60,.solid,.face 16,.edge 62,.face 17,.edge 69,.face 22,.face 26,.edge 88,.face 27],
  [.vertex,.vertex,.vertex,.edge 0,.vertex,.edge 1,.edge 2,.vertex,.edge 3,.edge 4,.face 0,.vertex,.edge 5,.vertex,.edge 6,.edge 7,.face 1,.vertex,.edge 8,.edge 9,.face 2,.vertex,.vertex,.vertex,.edge 10,.vertex,.edge 11,.vertex,.edge 12,.edge 13,.face 3,.edge 14,.vertex,.edge 15,.edge 16,.face 4,.edge 17,.edge 18,.face 5,.edge 21,.face 6,.edge 28,.vertex,.edge 29,.vertex,.face 8,.edge 31,.face 9,.edge 34,.edge 40,.vertex,.vertex,.edge 41,.face 11,.edge 42,.face 12,.edge 44,.vertex,.face 14,.edge 52,.edge 55,.vertex,.edge 56,.face 15,.edge 57,.vertex,.edge 58,.vertex,.edge 60,.solid,.face 16,.edge 62,.face 17,.edge 69,.face 26,.edge 88,.face 27],
  [.vertex,.vertex,.vertex,.edge 0,.vertex,.edge 1,.edge 2,.vertex,.edge 3,.edge 4,.face 0,.vertex,.edge 5,.vertex,.edge 6,.edge 7,.face 1,.vertex,.edge 8,.edge 9,.face 2,.vertex,.vertex,.vertex,.edge 10,.vertex,.edge 11,.vertex,.edge 12,.edge 13,.face 3,.edge 14,.vertex,.edge 15,.edge 16,.face 4,.edge 17,.edge 18,.face 5,.edge 21,.face 6,.edge 28,.vertex,.vertex,.edge 29,.face 8,.edge 31,.face 9,.edge 34,.edge 40,.vertex,.vertex,.edge 41,.face 11,.edge 42,.face 12,.edge 44,.edge 48,.vertex,.edge 49,.vertex,.face 13,.edge 50,.edge 51,.face 14,.edge 55,.face 15,.edge 57,.solid,.face 16,.face 26],
  [.vertex,.vertex,.vertex,.edge 0,.vertex,.edge 1,.edge 2,.vertex,.edge 3,.edge 4,.face 0,.vertex,.edge 5,.vertex,.edge 6,.edge 7,.face 1,.vertex,.edge 8,.edge 9,.face 2,.vertex,.vertex,.vertex,.edge 10,.vertex,.edge 11,.vertex,.edge 12,.edge 13,.face 3,.edge 14,.vertex,.edge 15,.edge 16,.face 4,.edge 17,.edge 18,.face 5,.edge 21,.face 6,.vertex,.vertex,.edge 24,.edge 25,.vertex,.edge 26,.edge 27,.face 7,.edge 28,.edge 29,.face 8,.face 9,.edge 40,.vertex,.vertex,.edge 41,.face 11,.edge 42,.face 12,.edge 44,.edge 48,.edge 49,.vertex,.face 13,.edge 50,.face 14,.face 15,.edge 57,.solid,.face 16],
  [.vertex,.vertex,.vertex,.edge 0,.vertex,.edge 1,.edge 2,.vertex,.edge 3,.edge 4,.face 0,.vertex,.edge 5,.vertex,.edge 6,.edge 7,.face 1,.vertex,.edge 8,.edge 9,.face 2,.vertex,.vertex,.vertex,.edge 10,.vertex,.edge 11,.vertex,.edge 12,.edge 13,.face 3,.edge 14,.vertex,.edge 15,.edge 16,.face 4,.edge 17,.edge 18,.face 5,.edge 21,.face 6,.vertex,.vertex,.edge 24,.edge 25,.vertex,.edge 26,.edge 27,.face 7,.edge 28,.edge 29,.face 8,.face 9,.vertex,.vertex,.edge 36,.edge 37,.vertex,.edge 38,.edge 39,.face 10,.edge 40,.edge 41,.face 11,.face 12,.edge 48,.edge 49,.face 13,.face 14,.face 15,.solid],
  [.vertex,.face 43,.edge 135,.vertex,.vertex,.edge 136,.vertex,.edge 137,.vertex,.vertex,.edge 138,.edge 139,.solid,.face 44,.edge 140,.vertex,.edge 141,.vertex,.edge 142,.face 45,.edge 143,.vertex,.edge 144,.face 46,.edge 145,.edge 146,.vertex,.edge 147,.face 47,.edge 148,.vertex,.edge 149,.vertex,.vertex,.edge 150,.edge 151,.face 48,.edge 152,.face 49,.edge 153,.face 50,.edge 154,.vertex,.vertex,.edge 155,.edge 156,.vertex,.edge 157,.face 51,.edge 158,.edge 159,.face 52,.face 53,.edge 160,.edge 161,.face 54,.face 55],
  [.vertex,.edge 110,.vertex,.edge 111,.vertex,.vertex,.face 36,.edge 112,.edge 113,.face 37,.edge 114,.vertex,.edge 115,.vertex,.edge 116,.face 43,.edge 135,.vertex,.vertex,.edge 136,.vertex,.edge 137,.edge 138,.solid,.face 44,.edge 140,.vertex,.edge 141,.vertex,.edge 142,.face 45,.edge 143,.vertex,.edge 144,.face 46,.edge 146,.vertex,.edge 147,.face 47,.edge 148,.vertex,.edge 151,.face 48,.edge 152,.face 50,.edge 154,.vertex,.edge 156,.vertex,.edge 157,.face 51,.edge 159,.face 53,.edge 160,.edge 161,.face 54,.face 55],
  [.vertex,.edge 110,.vertex,.edge 111,.vertex,.vertex,.face 36,.edge 112,.edge 113,.face 37,.edge 114,.vertex,.edge 115,.vertex,.edge 116,.face 43,.edge 135,.vertex,.vertex,.edge 136,.vertex,.edge 137,.edge 138,.solid,.face 44,.edge 140,.vertex,.edge 141,.vertex,.edge 142,.face 45,.edge 143,.vertex,.edge 144,.face 46,.edge 146,.vertex,.edge 147,.face 47,.edge 148,.vertex,.edge 151,.face 48,.edge 152,.vertex,.face 50,.edge 154,.edge 156,.vertex,.edge 157,.face 51,.edge 159,.face 53,.edge 160,.edge 161,.face 54,.face 55],
  [.vertex,.edge 110,.vertex,.edge 111,.vertex,.vertex,.face 36,.edge 112,.edge 113,.face 37,.edge 114,.vertex,.edge 115,.vertex,.edge 116,.vertex,.face 40,.edge 124,.vertex,.edge 125,.vertex,.vertex,.edge 126,.edge 127,.face 43,.edge 135,.vertex,.edge 136,.vertex,.edge 137,.edge 138,.solid,.face 44,.edge 140,.vertex,.edge 141,.face 45,.edge 143,.vertex,.edge 144,.face 46,.edge 146,.face 47,.edge 148,.vertex,.edge 151,.face 48,.edge 152,.face 50,.edge 154,.edge 156,.vertex,.edge 157,.face 51,.face 53,.edge 161,.face 55],
  [.vertex,.vertex,.edge 96,.vertex,.edge 97,.vertex,.edge 98,.vertex,.edge 99,.edge 100,.face 32,.edge 101,.vertex,.edge 102,.vertex,.face 33,.edge 103,.edge 104,.vertex,.face 34,.edge 105,.edge 110,.vertex,.edge 111,.vertex,.face 36,.edge 113,.face 37,.edge 114,.vertex,.edge 115,.face 40,.edge 124,.vertex,.edge 127,.face 43,.edge 135,.vertex,.edge 136,.vertex,.edge 138,.solid,.face 44,.edge 140,.vertex,.edge 141,.face 45,.edge 143,.vertex,.edge 144,.face 47,.edge 148,.vertex,.edge 151,.face 48,.edge 152,.face 50,.edge 156,.vertex,.edge 157,.face 53,.edge 161,.face 55],
  [.vertex,.vertex,.edge 96,.vertex,.edge 97,.vertex,.edge 98,.vertex,.edge 99,.edge 100,.face 32,.edge 101,.vertex,.edge 102,.vertex,.face 33,.edge 103,.edge 104,.vertex,.face 34,.edge 105,.edge 110,.vertex,.vertex,.edge 111,.face 36,.edge 113,.vertex,.face 37,.edge 114,.edge 115,.face 40,.edge 124,.vertex,.edge 127,.vertex,.edge 128,.vertex,.edge 129,.vertex,.face 41,.edge 130,.edge 131,.face 42,.edge 132,.edge 133,.vertex,.edge 134,.face 43,.edge 135,.solid,.face 44,.edge 141,.face 47,.face 50,.edge 156,.face 53],
  [.vertex,.vertex,.edge 96,.vertex,.edge 97,.vertex,.edge 98,.vertex,.edge 99,.edge 100,.face 32,.edge 101,.vertex,.edge 102,.vertex,.face 33,.edge 103,.edge 104,.vertex,.face 34,.edge 105,.vertex,.vertex,.vertex,.edge 106,.edge 107,.vertex,.edge 108,.edge 109,.face 35,.edge 110,.edge 111,.face 36,.face 37,.edge 115,.face 40,.edge 124,.vertex,.edge 127,.vertex,.edge 128,.edge 129,.vertex,.face 41,.edge 130,.face 42,.edge 133,.vertex,.edge 134,.face 43,.edge 135,.solid,.face 44,.edge 141,.face 50,.edge 156,.face 53],
  [.vertex,.vertex,.vertex,.edge 96,.vertex,.edge 97,.vertex,.edge 98,.vertex,.edge 99,.edge 100,.face 32,.edge 101,.vertex,.edge 102,.vertex,.face 33,.edge 103,.edge 104,.vertex,.face 34,.edge 105,.vertex,.vertex,.edge 106,.edge 107,.vertex,.edge 108,.edge 109,.face 35,.edge 110,.edge 111,.face 36,.face 37,.edge 115,.face 40,.edge 124,.vertex,.edge 127,.vertex,.edge 128,.edge 129,.vertex,.face 41,.edge 130,.face 42,.edge 133,.vertex,.edge 134,.face 43,.edge 135,.solid,.face 44,.edge 141,.face 50,.edge 156,.face 53],
  [.vertex,.vertex,.vertex,.edge 96,.vertex,.edge 97,.vertex,.edge 98,.vertex,.edge 99,.edge 100,.face 32,.edge 101,.vertex,.vertex,.edge 102,.face 33,.edge 103,.edge 104,.vertex,.face 34,.edge 105,.vertex,.vertex,.edge 106,.edge 107,.vertex,.edge 108,.edge 109,.face 35,.edge 110,.edge 111,.face 36,.face 37,.edge 115,.vertex,.vertex,.edge 117,.edge 118,.vertex,.edge 119,.edge 120,.face 38,.edge 121,.edge 122,.vertex,.face 39,.edge 123,.face 40,.edge 128,.edge 129,.face 41,.face 42,.edge 133,.face 43,.solid,.face 50],
  [.edge 175,.vertex,.vertex,.face 61,.edge 176,.vertex,.edge 177,.vertex,.edge 178,.vertex,.edge 179,.face 62,.edge 180,.vertex,.edge 181,.vertex,.edge 182,.solid,.face 63,.edge 183,.vertex,.edge 184,.face 64,.edge 185,.face 65,.edge 186,.vertex,.edge 187,.vertex,.edge 188,.face 66,.edge 189,.face 67,.edge 190,.edge 191,.face 68,.face 69],
  [.vertex,.vertex,.edge 162,.vertex,.edge 163,.edge 164,.face 56,.edge 165,.vertex,.edge 166,.vertex,.face 57,.edge 167,.face 58,.edge 168,.vertex,.edge 169,.edge 175,.vertex,.face 61,.edge 176,.vertex,.edge 178,.vertex,.edge 179,.face 62,.edge 180,.vertex,.edge 181,.solid,.face 63,.edge 183,.vertex,.edge 184,.face 65,.edge 186,.vertex,.edge 187,.face 66,.edge 189,.face 67,.edge 191,.face 69],
  [.vertex,.vertex,.edge 162,.vertex,.edge 163,.edge 164,.face 56,.edge 165,.vertex,.edge 166,.vertex,.face 57,.edge 167,.face 58,.edge 168,.vertex,.edge 169,.edge 175,.vertex,.face 61,.edge 176,.vertex,.edge 178,.vertex,.edge 179,.face 62,.edge 180,.vertex,.edge 181,.solid,.face 63,.edge 183,.vertex,.edge 184,.vertex,.face 65,.edge 186,.edge 187,.face 66,.edge 189,.face 67,.edge 191,.face 69],
  [.vertex,.vertex,.edge 162,.vertex,.edge 163,.edge 164,.face 56,.edge 165,.vertex,.edge 166,.vertex,.face 57,.edge 167,.face 58,.edge 168,.vertex,.edge 169,.edge 175,.vertex,.face 61,.edge 176,.vertex,.edge 178,.vertex,.edge 179,.face 62,.edge 180,.vertex,.edge 181,.solid,.face 63,.edge 183,.vertex,.edge 184,.vertex,.face 65,.edge 186,.edge 187,.face 66,.edge 189,.face 67,.edge 191,.face 69],
  [.vertex,.vertex,.edge 162,.vertex,.edge 163,.edge 164,.face 56,.edge 165,.vertex,.edge 166,.vertex,.face 57,.edge 167,.face 58,.edge 168,.vertex,.edge 169,.vertex,.edge 170,.vertex,.vertex,.edge 171,.vertex,.edge 172,.face 59,.edge 173,.face 60,.edge 174,.edge 175,.face 61,.edge 178,.face 62,.edge 181,.solid,.face 65,.edge 187,.face 67],
  [.vertex,.edge 192,.vertex,.edge 193,.vertex,.face 70,.vertex,.edge 194,.edge 195,.edge 196,.vertex,.face 71,.edge 197,.vertex,.edge 198,.face 72,.edge 199,.vertex,.edge 200,.solid,.face 73,.edge 201,.vertex,.edge 202,.face 74,.edge 203,.face 75]
]

def placed (c : Context) := (entries c).zip (kinds c)
def stg (b : Bool) : Stage := if b then 1 else 0
def dim : Kind → ℕ | .vertex => 0 | .edge _ => 1 | .face _ => 2 | .solid => 3

def kindOK (c : Context) (r : Entry) : Kind → Bool
  | .vertex => decide (∀ j : Fin 4, r.oldPoint j % 2 = 0 ∧ r.newPoint j % 2 = 0)
  | .edge e => decide (R148ActualWholeMacroEdges.colour e = sourceColour c ∧
      r.slots.toFinset = (R148ActualWholeMacroEdges.labels e).toFinset)
  | .face f => decide (IsFaceAt c f ∧ r.slots.toFinset = [(18,sourceColour c),(faceState f).2].toFinset)
  | .solid => decide (r.slots.toFinset = [(18,sourceColour c)].toFinset)

def twoEnds (b : Bool) (e : R148ActualWholeMacroEdges.EdgeId) : List Z4 :=
  [doubleVec (R148ActualWholeMacroEdges.initial b e), doubleVec (R148ActualWholeMacroEdges.terminal b e)]

def boundaryMask (b : Bool) (c : Context) : Kind → ℕ
  | .vertex => 0
  | .edge e => mask (twoEnds b e)
  | .face f => mask (edgesAt (stg b) f)
  | .solid => R148RegisteredFrontierData.boundaryBits b (sourceColour c)

def modelMask (b : Bool) (c : Context) (r : Entry) : Kind → ℕ
  | .vertex => 2^(key (sample b r))
  | .edge e => full b c (R148ActualWholeMacroEdges.labels e)
  | .face f => R148RegisteredFrontierData.faceBits b f
  | .solid => rootBits b c

def model (b : Bool) (c : Context) (r : Entry) : Kind → Set R4
  | .vertex => {centre (sample b r)}
  | .edge e => R148ActualWholeMacroEdges.edgeBody b e
  | .face f => bodyAt (stg b) f
  | .solid => macroCarrier (0,sourceColour c) (level b)

def rim (b : Bool) (c : Context) : Kind → Set R4
  | .vertex => ∅
  | .edge e => ⋃ a ∈ twoEnds b e, closedCell a
  | .face f => rimAt (stg b) f
  | .solid => R148RegisteredFrontierMasks.literalBoundary b (sourceColour c)

def pairOK (b : Bool) (c : Context) (r : Entry) (k : Kind) : Bool :=
  let m := modelMask b c r k
  let v := boundaryMask b c k
  decide (full b c r.slots = m ∧ (m &&& v) = v ∧ opened b c r.slots = (m ^^^ v))

def rowOK (c : Context) : Bool :=
  decide ((placed c).map Prod.fst = entries c) &&
  (placed c).all fun p => decide (dim p.2 = 4-p.1.slots.toFinset.card) &&
    kindOK c p.1 p.2 && pairOK false c p.1 p.2 && pairOK true c p.1 p.2

private theorem bound0 : rowOK 0 = true := by decide +kernel
private theorem bound1 : rowOK 1 = true := by decide +kernel
private theorem bound2 : rowOK 2 = true := by decide +kernel
private theorem bound3 : rowOK 3 = true := by decide +kernel
private theorem bound4 : rowOK 4 = true := by decide +kernel
private theorem bound5 : rowOK 5 = true := by decide +kernel
private theorem bound6 : rowOK 6 = true := by decide +kernel
private theorem bound7 : rowOK 7 = true := by decide +kernel
private theorem bound8 : rowOK 8 = true := by decide +kernel
private theorem bound9 : rowOK 9 = true := by decide +kernel
private theorem bound10 : rowOK 10 = true := by decide +kernel
private theorem bound11 : rowOK 11 = true := by decide +kernel
private theorem bound12 : rowOK 12 = true := by decide +kernel
private theorem bound13 : rowOK 13 = true := by decide +kernel
private theorem bound14 : rowOK 14 = true := by decide +kernel
private theorem bound15 : rowOK 15 = true := by decide +kernel
private theorem bound16 : rowOK 16 = true := by decide +kernel
private theorem bound17 : rowOK 17 = true := by decide +kernel
private theorem bound18 : rowOK 18 = true := by decide +kernel
private theorem bound19 : rowOK 19 = true := by decide +kernel
private theorem bound20 : rowOK 20 = true := by decide +kernel
private theorem bound21 : rowOK 21 = true := by decide +kernel
private theorem bound22 : rowOK 22 = true := by decide +kernel
private theorem bound23 : rowOK 23 = true := by decide +kernel
private theorem bound24 : rowOK 24 = true := by decide +kernel
private theorem bound25 : rowOK 25 = true := by decide +kernel
private theorem bound26 : rowOK 26 = true := by decide +kernel
private theorem bound27 : rowOK 27 = true := by decide +kernel
private theorem bound28 : rowOK 28 = true := by decide +kernel
private theorem bound29 : rowOK 29 = true := by decide +kernel
private theorem bound30 : rowOK 30 = true := by decide +kernel
private theorem bound31 : rowOK 31 = true := by decide +kernel
theorem all_typed (c : Context) : rowOK c = true := by
  fin_cases c
  · exact bound0
  · exact bound1
  · exact bound2
  · exact bound3
  · exact bound4
  · exact bound5
  · exact bound6
  · exact bound7
  · exact bound8
  · exact bound9
  · exact bound10
  · exact bound11
  · exact bound12
  · exact bound13
  · exact bound14
  · exact bound15
  · exact bound16
  · exact bound17
  · exact bound18
  · exact bound19
  · exact bound20
  · exact bound21
  · exact bound22
  · exact bound23
  · exact bound24
  · exact bound25
  · exact bound26
  · exact bound27
  · exact bound28
  · exact bound29
  · exact bound30
  · exact bound31

theorem binding (c : Context) (r : Entry) (hr : r ∈ entries c) :
    ∃ k : Kind, (r,k) ∈ placed c := by
  have h := Bool.and_eq_true_iff.mp (all_typed c)
  have he : (placed c).map Prod.fst = entries c := of_decide_eq_true h.1
  rw [← he] at hr
  obtain ⟨⟨a,k⟩,hp,ha⟩ := List.mem_map.mp hr
  exact ⟨k,ha ▸ hp⟩

theorem evidence (b : Bool) (c : Context) (r : Entry) (k : Kind) (hp : (r,k) ∈ placed c) :
    dim k = 4-r.slots.toFinset.card ∧ kindOK c r k = true ∧
    full b c r.slots = modelMask b c r k ∧
    modelMask b c r k &&& boundaryMask b c k = boundaryMask b c k ∧
    opened b c r.slots = (modelMask b c r k ^^^ boundaryMask b c k) := by
  have cc := Bool.and_eq_true_iff.mp (all_typed c)
  have h := List.all_eq_true.mp cc.2 (r,k) hp
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  have pair : pairOK b c r k = true := by cases b; exact h.1.2; exact h.2
  exact ⟨h.1.1.1,h.1.1.2,of_decide_eq_true pair⟩

theorem at_vertex (a : Z4) (he : ∀ j, a j % 2=0) (x : R4) :
    atom x = a ↔ x = centre a := by
  constructor
  · intro hx
    have hmem : x ∈ closedCell a := (mem_closedCell _ _).mpr (by rw [hx]; exact self_subcell a)
    funext j
    have hb := hmem j
    have even := he j
    have lo : 2*(a j/2) = a j := by omega
    have hi : (a j+1)/2 = a j/2 := by omega
    rw [hi] at hb
    have eqn := le_antisymm hb.2 hb.1
    have cast : (2:ℝ)*((a j/2 : ℤ):ℝ) = (a j:ℝ) := by exact_mod_cast lo
    change x j = (a j : ℝ)/2
    linarith
  · rintro rfl
    exact atom_centre a

theorem model_spec (b : Bool) (c : Context) (r : Entry) (k : Kind)
    (hk : kindOK c r k = true) (hs : Grid (sample b r)) (x : R4) (hx : Grid (atom x)) :
    (modelMask b c r k).testBit (key (atom x)) = true ↔ x ∈ model b c r k := by
  cases k with
  | vertex =>
    have hh : ∀ j : Fin 4, r.oldPoint j % 2 = 0 ∧ r.newPoint j % 2 = 0 := of_decide_eq_true hk
    have ev (j : Fin 4) : sample b r j % 2=0 := by cases b; exact (hh j).1; exact (hh j).2
    change (2^(key (sample b r))).testBit (key (atom x)) = true ↔ x = _
    rw [Nat.testBit_two_pow,decide_eq_true_eq,← at_vertex _ ev x]
    exact ⟨fun e => (key_injective hs hx e).symm,fun e => congrArg key e.symm⟩
  | edge e =>
    have h : R148ActualWholeMacroEdges.colour e = sourceColour c ∧ _ := of_decide_eq_true hk
    rw [modelMask,full_mem _ _ _ _ hx,model,R148ActualWholeMacroEdges.edge_eq_three]
    refine ⟨fun z => z.2,fun z => ⟨?_,z⟩⟩
    have root := R148ActualWholeMacroEdges.root_mem ((R148ActualWholeMacroEdges.edge_eq_three b e).symm ▸ z)
    simpa only [h.1, R148ActualWholeMacroEdges.stage, R148GlobalLabelContext.level] using root
  | face f =>
    rw [modelMask,← R148RegisteredFrontierData.faceBits_spec,
      R148RegisteredFrontierMasks.faceMask_spec _ _ _ hx]
    cases b <;> rfl
  | solid => exact R148ActualLabelBinding.root_mem _ _ _ hx

theorem rim_spec (b : Bool) (c : Context) (k : Kind) (x : R4) (hx : Grid (atom x)) :
    (boundaryMask b c k).testBit (key (atom x)) = true ↔ x ∈ rim b c k := by
  cases k with
  | vertex => simp [boundaryMask,rim]
  | edge e => simpa [boundaryMask,rim] using mask_spec (twoEnds b e) x hx
  | face f => simpa [boundaryMask,rim,rimAt] using mask_spec (edgesAt (stg b) f) x hx
  | solid =>
    rw [boundaryMask,← R148RegisteredFrontierData.boundaryBits_spec]
    exact R148RegisteredFrontierMasks.exteriorMask_spec _ _ _ hx

/-- Whole closed carrier and its full exact-label interior at every real
point of the normalized central body. -/
theorem physical_binding (b : Bool) (c : Context) (r : Entry) (k : Kind)
    (hr : r ∈ entries c) (hp : (r,k) ∈ placed c) (x : R4)
    (hx : x ∈ macroCarrier (0,sourceColour c) (level b)) :
    ((∀ p ∈ r.slots, x ∈ macroCarrier (slotRoot p) (level b)) ↔ x ∈ model b c r k) ∧
    (localLabel b c x = tags r.slots ↔ x ∈ model b c r k ∧ x ∉ rim b c k) := by
  have grid := central_grid b _ x (level_eq b ▸ hx)
  have hv := sample_at b c r hr
  have gc := central_grid b _ _ (level_eq b ▸ hv.1)
  rw [atom_centre] at gc
  obtain ⟨_,hk,hf,hs,ho⟩ := evidence b c r k hp
  have act (p : Neighbour) (hm : p ∈ r.slots) : R148MarkedNeighbourParents.active c p = true := by
    have he : p ∈ localLabel b c (centre (sample b r)) := hv.2.symm ▸ (mem_tags _ _).mpr hm
    exact he.1
  have m := model_spec b c r k hk gc x grid
  have a := full_mem b c r.slots x grid
  have o := opened_mem b c r.slots act x grid
  simp only [hx,true_and] at a o
  refine ⟨a.symm.trans (by rw [hf]; exact m),?_⟩
  rw [← o,ho,← hs]
  rw [Nat.testBit_xor,Nat.testBit_and]
  rw [← m,← rim_spec _ _ _ _ grid]
  cases (modelMask b c r k).testBit (key (atom x)) <;>
    cases (boundaryMask b c k).testBit (key (atom x)) <;> decide

end RauzyN4.R148TypedLabelCells
