import RauzyN4.IncidenceContinuousLoops
import RauzyN4.OriginalGraphDisks

/-! Continuous loops in each concrete abstract parent/assembly graph have
actual continuous disk fillings in the SAME original coloured carrier.
The input loop need not be a finite word. The continuous realization, its
original edge parameters, word unsplitting and contraction are all proved.
No converse lift of arbitrary loops in the geometric image is assumed. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.Coloured.Common.ContinuousGraphs
open Data OccurrenceData FillingData FillingChecks ParentGraphs GraphFilling
set_option maxHeartbeats 4000000

abbrev Model (p : ParentId) (b : Bool) := AbstractGraph.Incidence.Space (ParentGraphs.graph p b)

def realization (p : ParentId) (b : Bool) : C(Model p b,Carrier p) :=
  AbstractGraph.Incidence.forward (ParentGraphs.graph p b)

theorem realization_vertex (p : ParentId) (b : Bool) (v : VertexId) :
    realization p b (AbstractGraph.Incidence.vertexNode (ParentGraphs.graph p b) v)=ParentGraphs.point p b v :=
  AbstractGraph.Incidence.forward_vertex (ParentGraphs.graph p b) v

theorem realization_original_edge_parameter (p : ParentId) (b : Bool) (e : EdgeSlot) (t : unitInterval) :
    (realization p b (AbstractGraph.Incidence.edgePath (ParentGraphs.graph p b) e t) : R4)=
      FillingGeometry.physicalValue (edgeId (graphId p b) e) (AbstractGraph.Incidence.originalEdgeParameter t) := by
  have h := AbstractGraph.Incidence.forward_edgePath (ParentGraphs.graph p b) e t
  exact congrArg Subtype.val h

/-- Quantifies over every continuous abstract loop at every abstract point,
including interiors of edges, repeated edges and all padding components. -/
theorem every_continuous_graph_loop_contracts (p : ParentId) (b : Bool)
    {x : Model p b} (q : Path x x) :
    (q.map (realization p b).continuous).Homotopic (Path.refl (realization p b x)) := by
  apply AbstractGraph.Incidence.all_continuous_forward_loops_null (ParentGraphs.graph p b)
  intro v u hu
  have hc : walkChecked (graphId p b) v v u=true := by rwa [checked_binding] at hu
  exact every_original_graph_word_contracts p b v u hc

def originalContinuousGraphDisk (p : ParentId) (b : Bool) {x : Model p b} (q : Path x x) :
    C(PathDisk.Disk,Carrier p) := PathDisk.filling (every_continuous_graph_loop_contracts p b q)

theorem originalContinuousGraphDisk_boundary (p : ParentId) (b : Bool) {x : Model p b} (q : Path x x) :
    (originalContinuousGraphDisk p b q).comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall)=
      PathDisk.boundaryLoop (q.map (realization p b).continuous) := PathDisk.filling_boundary _

/-- Exact original boundary parameters, not merely equality of boundary images. -/
theorem originalContinuousGraphDisk_parameter (p : ParentId) (b : Bool) {x : Model p b}
    (q : Path x x) (t : unitInterval) :
    originalContinuousGraphDisk p b q (ContinuousMap.inclusion Metric.sphere_subset_closedBall (PathDisk.boundaryPoint t))=
      realization p b (q t) := PathDisk.filling_parameter _ t

def prefixedContinuousGraphDisk (n : ℕ) (p : ParentId) (w : Fin n → Fin 5) (b : Bool)
    {x : Model (terminalParent n p w) b} (q : Path x x) : C(PathDisk.Disk,R4) :=
  (prefixValue n p w).comp (originalContinuousGraphDisk (terminalParent n p w) b q)

theorem prefixedContinuousGraphDisk_mem (n : ℕ) (p : ParentId) (w : Fin n → Fin 5) (b : Bool)
    {x : Model (terminalParent n p w) b} (q : Path x x) (z : PathDisk.Disk) :
    prefixedContinuousGraphDisk n p w b q z ∈ HConnected.wordSet Parents.connectedSystem n p w := by
  rw [← prefixMap_image]
  exact ⟨originalContinuousGraphDisk (terminalParent n p w) b q z,
    (originalContinuousGraphDisk (terminalParent n p w) b q z).property,rfl⟩

theorem prefixedContinuousGraphDisk_parameter (n : ℕ) (p : ParentId) (w : Fin n → Fin 5) (b : Bool)
    {x : Model (terminalParent n p w) b} (q : Path x x) (t : unitInterval) :
    prefixedContinuousGraphDisk n p w b q
      (ContinuousMap.inclusion Metric.sphere_subset_closedBall (PathDisk.boundaryPoint t))=
      prefixMap n p w (realization (terminalParent n p w) b (q t)).val := by
  change prefixMap n p w (originalContinuousGraphDisk (terminalParent n p w) b q _).val=_
  rw [originalContinuousGraphDisk_parameter]

/-- Uniform radius control of the ENTIRE disk at every original prefix scale. -/
theorem prefixedContinuousGraphDisk_diameter (n : ℕ) (p : ParentId) (w : Fin (16*n) → Fin 5) (b : Bool)
    {x : Model (terminalParent (16*n) p w) b} (q : Path x x) (z z' : PathDisk.Disk) :
    dist (prefixedContinuousGraphDisk (16*n) p w b q z)
      (prefixedContinuousGraphDisk (16*n) p w b q z') ≤ (1/9 : ℝ)^n*18 :=
  HConnected.wordSet_diameter Parents.connectedSystem n p w
    (prefixedContinuousGraphDisk_mem (16*n) p w b q z)
    (prefixedContinuousGraphDisk_mem (16*n) p w b q z')

/-- The former finite-word interface is now upgraded to arbitrary continuous
graph loops, with actual original-carrier disks and all-prefix boundaries. -/
theorem every_prefixed_continuous_graph_loop_bounds_original_disk (n : ℕ) (p : ParentId)
    (w : Fin n → Fin 5) (b : Bool) {x : Model (terminalParent n p w) b} (q : Path x x) :
    ∃ F : C(PathDisk.Disk,R4),
      (∀ z,F z ∈ HConnected.wordSet Parents.connectedSystem n p w) ∧
      ∀ t : unitInterval,F (ContinuousMap.inclusion Metric.sphere_subset_closedBall (PathDisk.boundaryPoint t))=
        prefixMap n p w (realization (terminalParent n p w) b (q t)).val :=
  ⟨prefixedContinuousGraphDisk n p w b q,prefixedContinuousGraphDisk_mem n p w b q,
    prefixedContinuousGraphDisk_parameter n p w b q⟩

end RauzyN4.Coloured.Common.ContinuousGraphs
