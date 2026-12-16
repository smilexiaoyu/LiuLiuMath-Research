import RauzyN4.R148IndividualCellTransport
import RauzyN4.BingActualIntrinsicCellInstances

/-! The individual PL cells at all absolute rows of both macro stages.
The only arguments of the public theorem are the stage and the row indices. -/
noncomputable section
open Set DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.R148InstantiatedMacroCells
open R148LiteralMacroVertexOracle R148CubicalCellSemantics R148CubicalAtomPaths
open R148LiteralMaskSemantics R148GlobalLabelContext R148ActualLabelBinding R148CompleteLabelData
open R148TypedLabelCells R148CompleteMacroContexts R148FaceBoundaryWitnessData
open R148ActualWholeMacroEdges R148RegisteredEdgeEndpoints R148EdgeContactAtoms
open R148IndividualCellTransport
open BingActualCubicalCells BingBothStageFaceEdgeData BingBothStagePhysicalFaceRims
open BingLiteralPLFrameRealization
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 96000
set_option maxHeartbeats 12000000

def witness : EdgeId → EdgeOccurrence := ![279,280,281,282,283,284,285,286,287,288,469,470,471,472,473,474,475,102,103,104,105,106,107,108,550,551,552,553,369,370,371,372,34,35,36,37,590,591,592,593,254,255,256,257,72,73,74,75,524,525,526,527,152,153,154,155,156,344,345,346,347,348,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,706,707,708,709,710,711,712,713,714,715,773,774,775,776,625,626,627,628,629,630,631,834,835,836,837,838,839,840,686,687,688,689,753,754,755,756,757,758,759,598,599,600,601,602,603,604,605,606,607,608,609,610,611,612,613,614,615,616,617,618,619,620,621,622,623,624,861,862,863,864,865,866,867,868,929,930,931,932,933,844,845,846,847,848,849,850,851,852,853,854,855,856,857,858,859,860,938,939,940,941,942,943,944,945,946,947,948,949]

theorem witness_spec : ∀ e : EdgeId, (row (witness e)).kind = e := by decide

private theorem closed_point (p : Z4) : closedCell (doubleVec p) = {latticeVec p} := by
  ext x
  constructor
  · intro hx
    apply funext
    intro j
    have h := hx j
    have e₁ : doubleVec p j / 2 = p j := by change (p j+p j)/2 = p j; omega
    have e₂ : (doubleVec p j+1)/2 = p j := by change (p j+p j+1)/2 = p j; omega
    rw [e₁,e₂] at h
    exact le_antisymm h.2 h.1
  · rintro rfl j
    have e₁ : doubleVec p j / 2 = p j := by change (p j+p j)/2 = p j; omega
    have e₂ : (doubleVec p j+1)/2 = p j := by change (p j+p j+1)/2 = p j; omega
    rw [e₁,e₂]
    exact ⟨le_rfl,le_rfl⟩

private theorem ends_eq (b : Bool) (c : Context) (u : EdgeOccurrence) :
    rim b c (.edge (row u).kind) = zeros b u := by
  have l : initial b (row u).kind = atStage b (endpoint u false) := point_eq b u false
  have r : terminal b (row u).kind = atStage b (endpoint u true) := point_eq b u true
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha,hm⟩ := mem_iUnion₂.mp hx
    have which : a = doubleVec (initial b (row u).kind) ∨ a = doubleVec (terminal b (row u).kind) := by
      simpa [twoEnds] using ha
    rcases which with eqn | eqn
    · subst a
      rw [closed_point] at hm
      exact ⟨false,hm.trans (congrArg latticeVec l)⟩
    · subst a
      rw [closed_point] at hm
      exact ⟨true,hm.trans (congrArg latticeVec r)⟩
  · rintro ⟨t,ht⟩
    apply mem_iUnion₂.mpr
    cases t
    · refine ⟨doubleVec (initial b (row u).kind),by simp [twoEnds],?_⟩
      rw [closed_point]
      exact ht.trans (congrArg latticeVec l.symm)
    · refine ⟨doubleVec (terminal b (row u).kind),by simp [twoEnds],?_⟩
      rw [closed_point]
      exact ht.trans (congrArg latticeVec r.symm)

private theorem edge_cell (b : Bool) (c : Context) (e : EdgeId) :
    IsPLCellOn 1 (physicalProjection '' edgeBody b e)
      (physicalProjection '' (edgeBody b e ∩ rim b c (.edge e))) := by
  let u := witness e
  have he : (row u).kind = e := witness_spec e
  have eqn : rim b c (.edge e) = zeros b u := he ▸ ends_eq b c u
  have contains : zeros b u ⊆ edgeBody b e := by
    rintro x ⟨t,ht⟩
    rw [ht,← he]
    exact endpoint_on_edge b u t
  rw [eqn,inter_eq_right.mpr contains,← he]
  exact BingActualIntrinsicCellInstances.actual_edge_cell b u

theorem actual_model_cell (b : Bool) (c : Context) (r : Entry) (k : Kind)
    (_hr : r ∈ entries c) (hp : (r,k) ∈ placed c) :
    IsPLCellOn (dim k) (physicalProjection '' model b c r k)
      (physicalProjection '' (model b c r k ∩ rim b c k)) := by
  have hk := (evidence b c r k hp).2.1
  cases k with
  | vertex =>
    simpa [dim,model,rim] using
      BingActualIntrinsicCellInstances.singleton_cell (physicalProjection (centre (sample b r)))
  | edge e => exact edge_cell b c e
  | face f =>
    have h : IsFaceAt c f ∧ _ := of_decide_eq_true hk
    have inc : rimAt (stg b) f ⊆ bodyAt (stg b) f := by
      intro x hx
      obtain ⟨a,ha,hx⟩ := mem_iUnion₂.mp hx
      exact edge_subset_body _ _ ha hx
    change IsPLCellOn 2 (physicalFace (stg b) f)
      (physicalProjection '' (bodyAt (stg b) f ∩ rimAt (stg b) f))
    rw [inter_eq_right.mpr inc]
    exact BingActualIntrinsicCellInstances.actual_face_cell (stg b) c ⟨f,h.1⟩
  | solid =>
    have inc : R148RegisteredFrontierMasks.literalBoundary b (sourceColour c) ⊆
        macroCarrier (0,sourceColour c) (level b) := by
      intro x hx
      exact (level_eq b).symm ▸ hx.1
    change IsPLCellOn 3 (physicalProjection '' macroCarrier (0,sourceColour c) (level b))
      (physicalProjection '' (macroCarrier (0,sourceColour c) (level b) ∩
        R148RegisteredFrontierMasks.literalBoundary b (sourceColour c)))
    rw [inter_eq_right.mpr inc,← R148RegisteredParentFrontier.physical_frontier,level_eq]
    cases b
    · exact BingActualIntrinsicCellInstances.actual_macro_cell 0 (sourceColour c)
    · exact BingActualIntrinsicCellInstances.actual_macro_cell 1 (sourceColour c)

theorem individual_cells (b : Bool) : IndividualCells (level b) :=
  individuals_of_models b (actual_model_cell b)

end RauzyN4.R148InstantiatedMacroCells
