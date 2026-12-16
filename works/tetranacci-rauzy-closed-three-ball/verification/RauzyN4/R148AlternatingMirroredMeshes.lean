import RauzyN4.R148MirroredClosedCoverSequence
import RauzyN4.R148ReversePlanarRefinement
import RauzyN4.R148PlanarDiskModel
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
Actual- and reference-directed finite mesh steps are alternated, with no
mesh or matched-cover certificate supplied by the caller.  Their common
old-parent indices and their whole old-seam agreements are composed.  A
dependent state retains the actual tree and its genuine saved planar
mirroring at every dyadic stage.

The paired closed-relation limit constructs an actual homeomorphism from
the original Cell closure to the genuine planar Jordan closure, extending
the entire given original boundary map.  A fixed genuine planar reference
then gives a true closed Euclidean unit-disk homeomorphism for each actual
Cell, including its whole boundary and inside.  This does not assert the
later global BoundarySpace sphere, root gluing, or three-dimensional ball
conclusions.
-/

noncomputable section
open Set Filter Topology
open DifferentialGeometry.Topology

namespace RauzyN4.R148AlternatingMirroredMeshes
open R148FiniteJordanProtection R148JordanRefinementTree
open R148SynchronizedClosedMesh R148GraftedClosedMesh
open R148FiniteMirroredCellCovers R148ReversePlanarRefinement
open R148MirroredClosedCoverSequence

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8000

/-- The dependent pair retains a real actual tree and its whole saved
reference geometry, rather than merely closed-cover predicates. -/
abbrev MirroredState (P : Cell) (Q : PlanarCell)
    (e : ↥(range P.circle) ≃ₜ ↥Q.boundary) :=
  Σ T : Refinement P, MirroredTree T Q e

variable {P : Cell} {Q : PlanarCell}
variable {e : ↥(range P.circle) ≃ₜ ↥Q.boundary}

/-- The concrete compatibility data used by the paired-cover limit.  One
parent function is used by BOTH whole closed-cell containments. -/
structure CompatibleStep (A B : MirroredState P Q e) where
  parent : LeafIndex B.1 → LeafIndex A.1
  actual_parent : ∀ i, (sourceLeaf B.1 i).closed ⊆ (sourceLeaf A.1 (parent i)).closed
  reference_parent : ∀ i, (B.2.toCover.referenceLeaf i).closed ⊆
    (A.2.toCover.referenceLeaf (parent i)).closed
  seam_subset : A.1.seams ⊆ B.1.seams
  whole_seams_agree : ∀ x : ↥A.1.seams,
    (B.2.toCover.skeletonHomeomorph (Set.inclusion seam_subset x) : Schoenflies.Plane) =
      (A.2.toCover.skeletonHomeomorph x : _)

namespace CompatibleStep

def ofExtension {A B : MirroredState P Q e}
    (E : MirroredExtension A.2 B.2) : CompatibleStep A B where
  parent := E.parentIndex
  actual_parent := E.actual_parent_closed_subset
  reference_parent := E.reference_parent_closed_subset
  seam_subset := E.actual_seams_subset
  whole_seams_agree := E.whole_old_seams_agree

/-- Compose the actual-directed and reference-directed steps.  Whole
shared-set values and both closed-cell parents compose by the SAME index. -/
def trans {A B C : MirroredState P Q e}
    (AB : CompatibleStep A B) (BC : CompatibleStep B C) : CompatibleStep A C where
  parent := fun i => AB.parent (BC.parent i)
  actual_parent := fun i => (BC.actual_parent i).trans (AB.actual_parent (BC.parent i))
  reference_parent := fun i => (BC.reference_parent i).trans (AB.reference_parent (BC.parent i))
  seam_subset := AB.seam_subset.trans BC.seam_subset
  whole_seams_agree := fun x =>
    (BC.whole_seams_agree (Set.inclusion AB.seam_subset x)).trans (AB.whole_seams_agree x)

end CompatibleStep

/-- Convert structural-address whole-cell bounds back to the accepted
actual list-based mesh predicate.  Every actual listed leaf has an address. -/
theorem closedMeshBound_of_indexed {T : Refinement P} (ε : ℝ)
    (h : ∀ i : LeafIndex T, ∀ x ∈ (sourceLeaf T i).closed,
      ∀ y ∈ (sourceLeaf T i).closed, dist x y < ε) : closedMeshBound T ε := by
  intro D hD x hx y hy
  obtain ⟨i,hi⟩ := exists_sourceLeaf_of_mem T hD
  have hh := h i
  rw [hi] at hh
  exact hh x hx y hy

/-- One complete alternating finite step, retaining a concrete new tree,
all compatibility, and the two genuinely achieved WHOLE mesh bounds. -/
structure ClosedMeshStep (A : MirroredState P Q e) (ε : ℝ) where
  next : MirroredState P Q e
  compatible : CompatibleStep A next
  actual_mesh : closedMeshBound next.1 ε
  reference_mesh : ∀ i : LeafIndex next.1, ∀ x ∈ (next.2.toCover.referenceLeaf i).closed,
    ∀ y ∈ (next.2.toCover.referenceLeaf i).closed, dist x y < ε

/-- First graft the accepted actual small whole-cell refinements.  Then
the reverse finite constructor internally builds and realizes genuinely
small planar refinements.  No reference mesh, cover, chart, or map on an
actual interior is an input. -/
theorem exists_closed_mesh_step (A : MirroredState P Q e) (ε : ℝ) (hε : 0 < ε) :
    Nonempty (ClosedMeshStep A ε) := by
  let f : ∀ D : Cell, Refinement D := leafMeshRefinement ε hε
  let B : MirroredState P Q e := ⟨A.1.graft f,A.2.graft f⟩
  have hb : closedMeshBound B.1 ε :=
    graft_closedMeshBound A.1 f ε (fun D _ => leafMeshRefinement_mesh ε hε D)
  have hb' : ∀ i : LeafIndex B.1, ∀ x ∈ (sourceLeaf B.1 i).closed,
      ∀ y ∈ (sourceLeaf B.1 i).closed, dist x y < ε := by
    intro i x hx y hy
    exact hb (sourceLeaf B.1 i) (sourceLeaf_mem B.1 i) x hx y hy
  have AB : CompatibleStep A B :=
    CompatibleStep.ofExtension (MirroredExtension.ofGraft A.2 f)
  obtain ⟨T',N,E,ha,hr⟩ := exists_both_closed_mesh_step B.2 ε hε hb'
  have BC : CompatibleStep B (⟨T',N⟩ : MirroredState P Q e) :=
    CompatibleStep.ofExtension E
  exact ⟨{
    next := ⟨T',N⟩
    compatible := AB.trans BC
    actual_mesh := closedMeshBound_of_indexed ε ha
    reference_mesh := hr }⟩

def closedMeshStep (A : MirroredState P Q e) (ε : ℝ) (hε : 0 < ε) : ClosedMeshStep A ε :=
  Classical.choice (exists_closed_mesh_step A ε hε)

def dyadic (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

theorem dyadic_pos (n : ℕ) : 0 < dyadic n := by
  unfold dyadic
  exact pow_pos (by norm_num) n

theorem dyadic_tendsto : Tendsto dyadic atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0)
  exact tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)

/-- Stage zero is already an alternating small-mesh step, so its complete
actual and reference leaves both satisfy the level-zero bound. -/
def stateSequence (A : MirroredState P Q e) : ℕ → MirroredState P Q e
  | 0 => (closedMeshStep A (dyadic 0) (dyadic_pos 0)).next
  | n + 1 => (closedMeshStep (stateSequence A n) (dyadic (n + 1)) (dyadic_pos (n + 1))).next

def initialStep (A : MirroredState P Q e) : CompatibleStep A (stateSequence A 0) :=
  (closedMeshStep A (dyadic 0) (dyadic_pos 0)).compatible

def sequenceStep (A : MirroredState P Q e) (n : ℕ) :
    CompatibleStep (stateSequence A n) (stateSequence A (n + 1)) :=
  (closedMeshStep (stateSequence A n) (dyadic (n + 1)) (dyadic_pos (n + 1))).compatible

theorem stateSequence_actual_mesh (A : MirroredState P Q e) (n : ℕ) :
    closedMeshBound (stateSequence A n).1 (dyadic n) := by
  cases n with
  | zero => exact (closedMeshStep A (dyadic 0) (dyadic_pos 0)).actual_mesh
  | succ n => exact
      (closedMeshStep (stateSequence A n) (dyadic (n + 1)) (dyadic_pos (n + 1))).actual_mesh

theorem stateSequence_reference_mesh (A : MirroredState P Q e) (n : ℕ) :
    ∀ i : LeafIndex (stateSequence A n).1,
      ∀ x ∈ ((stateSequence A n).2.toCover.referenceLeaf i).closed,
      ∀ y ∈ ((stateSequence A n).2.toCover.referenceLeaf i).closed, dist x y < dyadic n := by
  cases n with
  | zero => exact (closedMeshStep A (dyadic 0) (dyadic_pos 0)).reference_mesh
  | succ n => exact
      (closedMeshStep (stateSequence A n) (dyadic (n + 1)) (dyadic_pos (n + 1))).reference_mesh

/-- All root criterion fields are constructed from the composed genuine
finite steps.  There is no remaining quantitative reference hypothesis. -/
def mirroredSequence (A : MirroredState P Q e) : MirroredSequence P Q e where
  tree := fun n => (stateSequence A n).1
  mirror := fun n => (stateSequence A n).2.toCover
  parent := fun n => (sequenceStep A n).parent
  actual_parent := fun n => (sequenceStep A n).actual_parent
  reference_parent := fun n => (sequenceStep A n).reference_parent
  seam_subset := fun n => (sequenceStep A n).seam_subset
  whole_seams_agree := fun n => (sequenceStep A n).whole_seams_agree

theorem mirroredSequence_actual_mesh (A : MirroredState P Q e) (n : ℕ) :
    closedMeshBound ((mirroredSequence A).tree n) (dyadic n) :=
  stateSequence_actual_mesh A n

theorem mirroredSequence_reference_mesh (A : MirroredState P Q e) (n : ℕ)
    (i : LeafIndex ((mirroredSequence A).tree n))
    (x y : Schoenflies.Plane)
    (hx : x ∈ (((mirroredSequence A).mirror n).referenceLeaf i).closed)
    (hy : y ∈ (((mirroredSequence A).mirror n).referenceLeaf i).closed) :
    dist x y < dyadic n := stateSequence_reference_mesh A n i x hx y hy

/-- Unconditional simultaneous dyadic WHOLE closed meshes, together with
the retained entire old skeleton map. -/
theorem exists_alternating_mirrored_meshes {T : Refinement P} (M : MirroredTree T Q e) :
    ∃ D : MirroredSequence P Q e,
      (∀ n, closedMeshBound (D.tree n) ((1 / 2 : ℝ) ^ n)) ∧
      (∀ n i (x y : Schoenflies.Plane),
        x ∈ ((D.mirror n).referenceLeaf i).closed →
        y ∈ ((D.mirror n).referenceLeaf i).closed → dist x y < (1 / 2 : ℝ) ^ n) ∧
      ∃ h : T.seams ⊆ (D.tree 0).seams, ∀ x : ↥T.seams,
        ((D.mirror 0).skeletonHomeomorph (Set.inclusion h x) : Schoenflies.Plane) =
          (M.toCover.skeletonHomeomorph x : _) := by
  let A : MirroredState P Q e := ⟨T,M⟩
  refine ⟨mirroredSequence A,mirroredSequence_actual_mesh A,?_,
    (initialStep A).seam_subset,(initialStep A).whole_seams_agree⟩
  intro n i x y hx hy
  exact stateSequence_reference_mesh A n i x hx y hy

/-- The whole-domain homeomorphism is now genuinely constructed, with
continuous inverse and EVERY original boundary value retained.  Neither
shrinking meshes nor a paired cover certificate is a caller input. -/
theorem exists_cell_homeomorph_extending_whole_boundary
    (P : Cell) (Q : PlanarCell) (e : ↥(range P.circle) ≃ₜ ↥Q.boundary) :
    ∃ H : P.closed ≃ₜ Q.closed, ∀ a : ↥(range P.circle),
      (H (Set.inclusion (R148CellBridges.circle_subset_closed P) a) : Schoenflies.Plane) =
        (e a : _) := by
  let A : MirroredState P Q e := ⟨Refinement.leaf P,MirroredTree.leaf P Q e⟩
  let D := mirroredSequence A
  exact D.exists_homeomorph_extending_whole_boundary dyadic dyadic_pos dyadic_tendsto
    (mirroredSequence_actual_mesh A)
    (fun n i x y hx hy => (stateSequence_reference_mesh A n i x hx y hy).le)

/-- The common original loop parameter constructs the full boundary map
automatically.  This uses only the two genuine boundary embeddings. -/
def canonicalBoundaryHomeomorph (P : Cell) (Q : PlanarCell) :
    ↥(range P.circle) ≃ₜ ↥Q.boundary :=
  P.embedded.isEmbedding.toHomeomorph.symm.trans Q.embedded.isEmbedding.toHomeomorph

theorem canonicalBoundaryHomeomorph_apply (P : Cell) (Q : PlanarCell) (t : loopCircle) :
    (canonicalBoundaryHomeomorph P Q ⟨P.circle t,mem_range_self t⟩ : Schoenflies.Plane) =
      Q.circle t := by
  change (Q.embedded.isEmbedding.toHomeomorph
    (P.embedded.isEmbedding.toHomeomorph.symm ⟨P.circle t,mem_range_self t⟩) :
    Schoenflies.Plane) = Q.circle t
  rw [P.embedded.isEmbedding.toHomeomorph_symm_apply]
  rfl

/-- No caller boundary map is needed: the constructed closed-domain
homeomorphism matches the entire original boundary parameter circle. -/
theorem exists_cell_homeomorph_matching_circle_parameters (P : Cell) (Q : PlanarCell) :
    ∃ H : P.closed ≃ₜ Q.closed, ∀ t : loopCircle,
      (H ⟨P.circle t,R148CellBridges.circle_subset_closed P (mem_range_self t)⟩ :
        Schoenflies.Plane) = Q.circle t := by
  obtain ⟨H,hH⟩ := exists_cell_homeomorph_extending_whole_boundary P Q
    (canonicalBoundaryHomeomorph P Q)
  exact ⟨H,fun t => (hH ⟨P.circle t,mem_range_self t⟩).trans
    (canonicalBoundaryHomeomorph_apply P Q t)⟩

theorem exists_cell_homeomorph (P : Cell) (Q : PlanarCell) : Nonempty (P.closed ≃ₜ Q.closed) := by
  obtain ⟨H,_⟩ := exists_cell_homeomorph_matching_circle_parameters P Q
  exact ⟨H⟩

/-! A fixed genuine planar cell removes the reference-model input. -/

/-- The actual standard unit sphere receives the complete loop parameter
through the existing additive-circle and complex orthonormal-basis maps. -/
def unitCircleParameterHomeomorph :
    loopCircle ≃ₜ ↥(Metric.sphere (0 : Schoenflies.Plane) 1) := by
  let r := Complex.orthonormalBasisOneI.repr
  let q : Circle ≃ₜ ↥(Metric.sphere (0 : Schoenflies.Plane) 1) :=
    r.toHomeomorph.subtype (fun z => by
      change z ∈ Metric.sphere (0 : ℂ) 1 ↔ r z ∈ Metric.sphere (0 : Schoenflies.Plane) 1
      rw [mem_sphere_zero_iff_norm,mem_sphere_zero_iff_norm,r.norm_map])
  exact (AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)).trans q

def unitCircleMap : C(loopCircle,Schoenflies.Plane) where
  toFun t := (unitCircleParameterHomeomorph t : Schoenflies.Plane)
  continuous_toFun := continuous_subtype_val.comp unitCircleParameterHomeomorph.continuous

theorem unitCircleMap_embedded : IsClosedEmbedding unitCircleMap := by
  have hi : Function.Injective unitCircleMap := by
    intro s t he
    exact unitCircleParameterHomeomorph.injective (Subtype.ext he)
  exact IsClosedEmbedding.of_continuous_injective_isClosedMap
    unitCircleMap.continuous hi unitCircleMap.continuous.isClosedMap

def unitCirclePlanarCell : PlanarCell := ⟨unitCircleMap,unitCircleMap_embedded⟩

theorem unitCirclePlanarCell_boundary :
    unitCirclePlanarCell.boundary = Metric.sphere (0 : Schoenflies.Plane) 1 := by
  apply Subset.antisymm
  · rintro x ⟨t,rfl⟩
    exact (unitCircleParameterHomeomorph t).property
  · intro x hx
    obtain ⟨t,ht⟩ := unitCircleParameterHomeomorph.surjective ⟨x,hx⟩
    exact ⟨t,congrArg Subtype.val ht⟩

/-- Surjectivity of the WHOLE boundary map and injectivity of the already
constructed closed-domain map identify its complete boundary preimage. -/
theorem homeomorph_boundary_mem_iff
    (P : Cell) (Q : PlanarCell) (e : ↥(range P.circle) ≃ₜ ↥Q.boundary)
    (H : P.closed ≃ₜ Q.closed)
    (hH : ∀ a : ↥(range P.circle),
      (H (Set.inclusion (R148CellBridges.circle_subset_closed P) a) : Schoenflies.Plane) =
        (e a : _)) (x : P.closed) :
    (H x : Schoenflies.Plane) ∈ Q.boundary ↔ (x : BoundarySpace) ∈ range P.circle := by
  constructor
  · intro hx
    obtain ⟨a,ha⟩ := e.surjective ⟨(H x : Schoenflies.Plane),hx⟩
    have he : H (Set.inclusion (R148CellBridges.circle_subset_closed P) a) = H x :=
      Subtype.ext ((hH a).trans (congrArg Subtype.val ha))
    have hax : (a : BoundarySpace) = (x : BoundarySpace) :=
      congrArg Subtype.val (H.injective he)
    exact hax ▸ a.property
  · intro hx
    have he := hH ⟨(x : BoundarySpace),hx⟩
    have hh := (e ⟨(x : BoundarySpace),hx⟩).property
    rw [← he] at hh
    exact hh

theorem closed_inside_iff_not_boundary (P : Cell) (x : P.closed) :
    (x : BoundarySpace) ∈ P.inside ↔ (x : BoundarySpace) ∉ range P.circle := by
  constructor
  · intro hx hb
    exact disjoint_left.mp (R148CellBridges.circle_not_inside P) hb hx
  · intro hx
    have hsplit : P.closed = P.inside ∪ range P.circle := by
      rw [Cell.closed,closure_eq_self_union_frontier,P.inside_frontier]
    exact ((hsplit ▸ x.property) : (x : BoundarySpace) ∈ P.inside ∪ range P.circle).resolve_right hx

/-- An actual Cell now has a genuine closed Euclidean unit-disk model,
with its WHOLE original boundary and inside exactly identified.  Every
finite tree, both mesh bounds, and the initial boundary correspondence are
constructed internally; the only input is the original actual Cell. -/
theorem exists_cell_closedDisk_homeomorph_with_boundary (P : Cell) :
    ∃ H : P.closed ≃ₜ ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
      (∀ x : P.closed,
        (H x : Schoenflies.Plane) ∈ Metric.sphere (0 : Schoenflies.Plane) 1 ↔
          (x : BoundarySpace) ∈ range P.circle) ∧
      (∀ x : P.closed,
        (H x : Schoenflies.Plane) ∈ Metric.ball (0 : Schoenflies.Plane) 1 ↔
          (x : BoundarySpace) ∈ P.inside) := by
  let Q := unitCirclePlanarCell
  let e := canonicalBoundaryHomeomorph P Q
  obtain ⟨F,hF⟩ := exists_cell_homeomorph_extending_whole_boundary P Q e
  let H := F.trans (R148PlanarDiskModel.closedDiskHomeomorph Q)
  have hb (x : P.closed) :
      (H x : Schoenflies.Plane) ∈ Metric.sphere (0 : Schoenflies.Plane) 1 ↔
        (x : BoundarySpace) ∈ range P.circle :=
    (R148PlanarDiskModel.closedDiskHomeomorph_mem_sphere_iff Q (F x)).trans
      (homeomorph_boundary_mem_iff P Q e F hF x)
  refine ⟨H,hb,?_⟩
  intro x
  have hball :
      (H x : Schoenflies.Plane) ∈ Metric.ball (0 : Schoenflies.Plane) 1 ↔
        (H x : Schoenflies.Plane) ∉ Metric.sphere (0 : Schoenflies.Plane) 1 := by
    rw [Metric.mem_ball,Metric.mem_sphere]
    constructor
    · intro hlt heq
      exact hlt.ne heq
    · intro hne
      exact lt_of_le_of_ne (Metric.mem_closedBall.mp (H x).property) hne
  exact hball.trans ((not_congr (hb x)).trans (closed_inside_iff_not_boundary P x).symm)

def cellClosedDiskHomeomorph (P : Cell) :
    P.closed ≃ₜ ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  Classical.choose (exists_cell_closedDisk_homeomorph_with_boundary P)

theorem cellClosedDiskHomeomorph_mem_sphere_iff (P : Cell) (x : P.closed) :
    (cellClosedDiskHomeomorph P x : Schoenflies.Plane) ∈ Metric.sphere (0 : Schoenflies.Plane) 1 ↔
      (x : BoundarySpace) ∈ range P.circle :=
  (Classical.choose_spec (exists_cell_closedDisk_homeomorph_with_boundary P)).1 x

theorem cellClosedDiskHomeomorph_mem_ball_iff (P : Cell) (x : P.closed) :
    (cellClosedDiskHomeomorph P x : Schoenflies.Plane) ∈ Metric.ball (0 : Schoenflies.Plane) 1 ↔
      (x : BoundarySpace) ∈ P.inside :=
  (Classical.choose_spec (exists_cell_closedDisk_homeomorph_with_boundary P)).2 x

end RauzyN4.R148AlternatingMirroredMeshes
