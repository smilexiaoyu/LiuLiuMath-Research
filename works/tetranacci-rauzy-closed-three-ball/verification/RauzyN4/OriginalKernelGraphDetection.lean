import RauzyN4.FrozenOriginalKernelGraphGoal
import RauzyN4.ActualTerminalBoundaryGraph
import RauzyN4.GlobalHNNFaithful

/-! The unchanged original local kernel in the actual terminal boundary graph.

The graph cover is produced from the specified terminal, its relative exterior,
and its entire PL boundary. Global faithfulness detects every ambient relation.
This gives neither triviality of the kernel nor faithfulness of a source map.
-/

noncomputable section
open Set Topology Function
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalKernelGraphDetection
open TerminalBoundaryGraphData ActualTerminalGraphDetector
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal SameKernelCommutatorGoal

set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Set E} {T : MixedCoreGoal.MultiCoreIn U}

theorem ambientMap_injective (D : ActualTerminalGraphCover T) (b : U) :
    Injective (ambientMap D b) :=
  GlobalHNNFaithful.detectorHom_injective D.leftOpen D.rightOpen
    D.left_injective D.right_injective D.open_cover
    D.leftOpen_isOpen D.rightOpen_isOpen b

theorem actual_source_relations (D : ActualTerminalGraphCover T) (b : U)
    {G : Type} [Group G] (f : G →* FundamentalGroup U b) :
    ((ambientMap D b).comp f).ker = f.ker :=
  GlobalHNNFaithful.exact_relation_kernel D.leftOpen D.rightOpen
    D.left_injective D.right_injective D.open_cover
    D.leftOpen_isOpen D.rightOpen_isOpen b f

theorem originalKernelMap_injective
    (inside : Bool) (O : Set Space3) (a : ↥(openSide inside ∩ O))
    {T : MixedCoreGoal.MultiCoreIn (openSide inside ∩ O)}
    (D : ActualTerminalGraphCover T) :
    Injective (originalKernelMap inside O a D) :=
  (ambientMap_injective D a).comp Subtype.val_injective

theorem original_frozen_goal :
    OriginalKernelGraphGoal.FrozenOriginalKernelGraphDetection := by
  intro inside O hO a T hT
  have hside : IsOpen (openSide inside) := by
    cases inside
    · exact euclideanOutside_isOpen
    · exact euclideanInside_isOpen
  obtain ⟨D⟩ := ActualTerminalBoundaryGraph.actual_terminal_boundary_graph
    Space3 (openSide inside ∩ O) (by simp) (hside.inter hO) T hT
  exact ⟨D, ambientMap_injective D a,
    originalKernelMap_injective inside O a D,
    fun G _ f => actual_source_relations D a f⟩

end RauzyN4.OriginalKernelGraphDetection
