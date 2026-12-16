import RauzyN4.TerminalBoundaryGraphData
import RauzyN4.GlobalHNNDetectionGoal
import RauzyN4.FrozenSameKernelCommutatorGoal

/-! The actual boundary-graph detector and literal original-kernel map.

These definitions retain the produced collar, its two prescribed open
neighborhoods, all actual overlap components and the original basepoint.
No ambient or kernel injection is built into the definitions.
-/

noncomputable section
open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualTerminalGraphDetector
open TerminalBoundaryGraphData GlobalHNNDetectionGoal

set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Set E} {T : MixedCoreGoal.MultiCoreIn U}

abbrev GraphGroup (D : ActualTerminalGraphCover T) :=
  DisconnectedOpenCoverGluing.DetectionGroup D.leftOpen D.rightOpen
    D.left_injective D.right_injective

def ambientMap (D : ActualTerminalGraphCover T) (b : U) :
    FundamentalGroup U b →* GraphGroup D :=
  detectorHom D.leftOpen D.rightOpen D.left_injective D.right_injective
    D.leftOpen_isOpen D.rightOpen_isOpen D.open_cover b

def coreToClosed (C : MixedCoreGoal.MultiCoreIn U) : C(C.carrier, actualCoreSide C) :=
  ⟨fun x => ⟨⟨x.val, C.inside x.property⟩, x.property⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩

def coreToLeftOpen (D : ActualTerminalGraphCover T) : C(T.carrier, D.leftOpen) :=
  D.leftInclusion.comp (coreToClosed T)

theorem coreToLeftOpen_actual (D : ActualTerminalGraphCover T) :
    (DifferentialGeometry.Topology.VanKampen.subsetToAmbient D.leftOpen).comp (coreToLeftOpen D) =
      ContinuousMap.inclusion T.inside := by
  ext x
  rfl

open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal SameKernelCommutatorGoal

def originalKernelMap (inside : Bool) (O : Set Space3)
    (a : ↥(openSide inside ∩ O))
    {T : MixedCoreGoal.MultiCoreIn (openSide inside ∩ O)}
    (D : ActualTerminalGraphCover T) : localKernel inside O a →* GraphGroup D :=
  (ambientMap D a).comp (localKernel inside O a).subtype

theorem originalKernelMap_actual (inside : Bool) (O : Set Space3)
    (a : ↥(openSide inside ∩ O))
    {T : MixedCoreGoal.MultiCoreIn (openSide inside ∩ O)}
    (D : ActualTerminalGraphCover T) (g : localKernel inside O a) :
    originalKernelMap inside O a D g = ambientMap D a g.val := rfl

end RauzyN4.ActualTerminalGraphDetector
