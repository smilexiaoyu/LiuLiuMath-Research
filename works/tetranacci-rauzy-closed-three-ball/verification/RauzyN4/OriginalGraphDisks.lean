import RauzyN4.OriginalGraphFillings
import RauzyN4.PathDiskExtension

/-! Exact original-carrier disk extensions for all checked parent/assembly
words, with every legal affine prefix retained. These are continuous disks,
not embedded disks or a disk classification of the original parent sets. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common.GraphFilling
open Data OccurrenceData FillingData FillingChecks ParentGraphs
set_option maxHeartbeats 4000000

def originalWordDisk (p : ParentId) (b : Bool) (v : VertexId) (u : EdgeWord)
    (h : walkChecked (graphId p b) v v u=true) : C(PathDisk.Disk,Carrier p) :=
  PathDisk.filling (every_original_graph_word_contracts p b v u h)

theorem originalWordDisk_boundary (p : ParentId) (b : Bool) (v : VertexId) (u : EdgeWord)
    (h : walkChecked (graphId p b) v v u=true) :
    (originalWordDisk p b v u h).comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall)=
      PathDisk.boundaryLoop (ParentGraphs.path p b v v u h) :=
  PathDisk.filling_boundary _

theorem originalWordDisk_parameter (p : ParentId) (b : Bool) (v : VertexId) (u : EdgeWord)
    (h : walkChecked (graphId p b) v v u=true) (t : unitInterval) :
    originalWordDisk p b v u h (ContinuousMap.inclusion Metric.sphere_subset_closedBall (PathDisk.boundaryPoint t))=
      ParentGraphs.path p b v v u h t := PathDisk.filling_parameter _ t

def terminalParent : (n : ℕ) → ParentId → (Fin n → Fin 5) → ParentId
  | 0,p,_ => p
  | n+1,p,w => terminalParent n (ParentData.childParent p (w 0)) (fun k => w k.succ)

def prefixMap : (n : ℕ) → ParentId → (Fin n → Fin 5) → R4 → R4
  | 0,_,_,x => x
  | n+1,p,w,x => branchAffine (Parents.label p (w 0))
      (prefixMap n (ParentData.childParent p (w 0)) (fun k => w k.succ) x)

theorem prefixMap_continuous (n : ℕ) (p : ParentId) (w : Fin n → Fin 5) : Continuous (prefixMap n p w) := by
  induction n generalizing p with
  | zero => exact continuous_id
  | succ n ih => exact (continuous_branchAffine _).comp (ih _ _)

theorem prefixMap_image (n : ℕ) (p : ParentId) (w : Fin n → Fin 5) :
    prefixMap n p w '' Parents.K (terminalParent n p w)=
      HConnected.wordSet Parents.connectedSystem n p w := by
  induction n generalizing p with
  | zero => exact image_id _
  | succ n ih =>
    change (fun x => branchAffine (Parents.label p (w 0))
      (prefixMap n (ParentData.childParent p (w 0)) (fun k => w k.succ) x)) ''
      Parents.K (terminalParent n (ParentData.childParent p (w 0)) (fun k => w k.succ))=_
    rw [← image_image,ih]
    rfl

def prefixValue (n : ℕ) (p : ParentId) (w : Fin n → Fin 5) : C(Carrier (terminalParent n p w),R4) :=
  ⟨fun x => prefixMap n p w x.val,(prefixMap_continuous n p w).comp continuous_subtype_val⟩

def prefixedWordDisk (n : ℕ) (p : ParentId) (w : Fin n → Fin 5) (b : Bool)
    (v : VertexId) (u : EdgeWord)
    (h : walkChecked (graphId (terminalParent n p w) b) v v u=true) : C(PathDisk.Disk,R4) :=
  (prefixValue n p w).comp (originalWordDisk (terminalParent n p w) b v u h)

theorem prefixedWordDisk_mem (n : ℕ) (p : ParentId) (w : Fin n → Fin 5) (b : Bool)
    (v : VertexId) (u : EdgeWord)
    (h : walkChecked (graphId (terminalParent n p w) b) v v u=true) (z : PathDisk.Disk) :
    prefixedWordDisk n p w b v u h z ∈ HConnected.wordSet Parents.connectedSystem n p w := by
  rw [← prefixMap_image]
  exact ⟨originalWordDisk (terminalParent n p w) b v u h z,
    (originalWordDisk (terminalParent n p w) b v u h z).property,rfl⟩

theorem prefixedWordDisk_boundary (n : ℕ) (p : ParentId) (w : Fin n → Fin 5) (b : Bool)
    (v : VertexId) (u : EdgeWord)
    (h : walkChecked (graphId (terminalParent n p w) b) v v u=true) (t : unitInterval) :
    prefixedWordDisk n p w b v u h
      (ContinuousMap.inclusion Metric.sphere_subset_closedBall (PathDisk.boundaryPoint t))=
      prefixMap n p w (ParentGraphs.path (terminalParent n p w) b v v u h t).val := by
  change prefixMap n p w (originalWordDisk (terminalParent n p w) b v u h _).val=_
  rw [originalWordDisk_parameter]

/-- The ENTIRE continuous disk has the same original prefix diameter bound,
not only its boundary or a finite approximating grid. -/
theorem prefixedWordDisk_diameter (n : ℕ) (p : ParentId) (w : Fin (16*n) → Fin 5) (b : Bool)
    (v : VertexId) (u : EdgeWord)
    (h : walkChecked (graphId (terminalParent (16*n) p w) b) v v u=true) (x y : PathDisk.Disk) :
    dist (prefixedWordDisk (16*n) p w b v u h x) (prefixedWordDisk (16*n) p w b v u h y) ≤
      (1/9 : ℝ)^n*18 :=
  HConnected.wordSet_diameter Parents.connectedSystem n p w
    (prefixedWordDisk_mem (16*n) p w b v u h x) (prefixedWordDisk_mem (16*n) p w b v u h y)

/-- Precise all-depth original singular disk statement. The input is any
checked finite graph loop; no assertion about an arbitrary root loop is hidden. -/
theorem every_prefixed_original_graph_word_bounds_disk (n : ℕ) (p : ParentId) (w : Fin n → Fin 5)
    (b : Bool) (v : VertexId) (u : EdgeWord)
    (h : walkChecked (graphId (terminalParent n p w) b) v v u=true) :
    ∃ F : C(PathDisk.Disk,R4),
      (∀ z,F z ∈ HConnected.wordSet Parents.connectedSystem n p w) ∧
      ∀ t : unitInterval,F (ContinuousMap.inclusion Metric.sphere_subset_closedBall (PathDisk.boundaryPoint t))=
        prefixMap n p w (ParentGraphs.path (terminalParent n p w) b v v u h t).val :=
  ⟨prefixedWordDisk n p w b v u h,prefixedWordDisk_mem n p w b v u h,prefixedWordDisk_boundary n p w b v u h⟩

end RauzyN4.Coloured.Common.GraphFilling
