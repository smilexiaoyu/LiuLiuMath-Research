import RauzyN4.SurfacePresentationCertified
import RauzyN4.CellAttachmentBasePi1
import DifferentialGeometry.Topology.PuncturedConnected
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Actual C0 surface geometry. The chart, disk and complement are outputs;
no triangulation, polygon word, free group, genus or disk certificate is input. -/
noncomputable section
open Set Topology
open scoped ContinuousMap Manifold
open DifferentialGeometry.Topology
namespace RauzyN4.SurfaceDiskGoal
open CompletionBoundarySurfaceGoal
set_option autoImplicit false
set_option Elab.async false

abbrev Plane := EuclideanSpace ℝ (Fin 2)

structure ChartDisk (S : Type) [TopologicalSpace S] where
  chart : OpenPartialHomeomorph Plane S
  margin : Metric.closedBall (0 : Plane) 2 ⊆ chart.source

def hole {S : Type} [TopologicalSpace S] (d : ChartDisk S) : Set S :=
  d.chart '' Metric.ball (0 : Plane) 1

def disk {S : Type} [TopologicalSpace S] (d : ChartDisk S) : Set S :=
  d.chart '' Metric.closedBall (0 : Plane) 1

def rim {S : Type} [TopologicalSpace S] (d : ChartDisk S) : Set S :=
  d.chart '' Metric.sphere (0 : Plane) 1

def core {S : Type} [TopologicalSpace S] (d : ChartDisk S) : Set S := (hole d)ᶜ

def coreInclusion {S : Type} [TopologicalSpace S] (d : ChartDisk S) : C(↥(core d),S) :=
  ⟨Subtype.val,continuous_subtype_val⟩

/-- All data live in the SAME surface; the entire core is retained. -/
def FrozenActualSurfaceDiskGoal : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S]
    [ChartedSpace Plane S] [CompactSpace S] [PathConnectedSpace S],
    ∀ (p b : S), p ≠ b → ∀ N : Set S, IsOpen N → p ∈ N →
      ∃ d : ChartDisk S, d.chart 0 = p ∧ disk d ⊆ N ∩ {b}ᶜ ∧
        IsOpen (hole d) ∧ IsCompact (disk d) ∧
        IsCompact (core d) ∧ IsPathConnected (core d) ∧
        core d ∪ disk d = univ ∧ core d ∩ disk d = rim d ∧
        frontier (hole d) = rim d

end RauzyN4.SurfaceDiskGoal
