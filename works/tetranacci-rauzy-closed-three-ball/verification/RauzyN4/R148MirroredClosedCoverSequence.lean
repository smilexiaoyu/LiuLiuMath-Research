import RauzyN4.R148FiniteMirroredCellCovers
import RauzyN4.R148GraftedClosedMesh
import RauzyN4.R148PairedMeshLimit

/-!
Concrete compatible mirrored sequences.  Full closed covers and both
incidence directions are derived from finite mirrored trees, rather than
being supplied as a reference-side cover certificate.  Actual dyadic mesh
and literal retention of every old seam are constructed unconditionally.

The limit criterion below still requires shrinking WHOLE reference leaves.
It does not assert that the forward mirrored construction has that property.
-/

noncomputable section
open Set Filter Topology
open DifferentialGeometry.Topology

namespace RauzyN4.R148MirroredClosedCoverSequence
open R148FiniteJordanProtection R148JordanRefinementTree
open R148FiniteMirroredCellCovers R148GraftedClosedMesh
open R148SynchronizedClosedMesh R148PairedMeshLimit

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option maxRecDepth 6000

/-- Geometry of a concrete sequence, without any mesh or whole-domain map
field.  The two full closed children use precisely the same old parent. -/
structure MirroredSequence (P : Cell) (Q : PlanarCell)
    (e : ↥(range P.circle) ≃ₜ ↥Q.boundary) where
  tree : ℕ → Refinement P
  mirror : ∀ n, FiniteMirroredCover (tree n) Q e
  parent : ∀ n, LeafIndex (tree (n + 1)) → LeafIndex (tree n)
  actual_parent : ∀ n i, (sourceLeaf (tree (n + 1)) i).closed ⊆
    (sourceLeaf (tree n) (parent n i)).closed
  reference_parent : ∀ n i, ((mirror (n + 1)).referenceLeaf i).closed ⊆
    ((mirror n).referenceLeaf (parent n i)).closed
  seam_subset : ∀ n, (tree n).seams ⊆ (tree (n + 1)).seams
  whole_seams_agree : ∀ n (x : ↥(tree n).seams),
    ((mirror (n + 1)).skeletonHomeomorph (Set.inclusion (seam_subset n) x) :
      Schoenflies.Plane) = ((mirror n).skeletonHomeomorph x : _)

def graftTreeSequence {P : Cell} (T : Refinement P)
    (F : ℕ → ∀ D : Cell, Refinement D) : ℕ → Refinement P
  | 0 => T
  | n + 1 => (graftTreeSequence T F n).graft (F n)

def graftMirrorSequence {P : Cell} {T : Refinement P} {Q : PlanarCell}
    {e : ↥(range P.circle) ≃ₜ ↥Q.boundary} (M : MirroredTree T Q e)
    (F : ℕ → ∀ D : Cell, Refinement D) :
    ∀ n, MirroredTree (graftTreeSequence T F n) Q e
  | 0 => M
  | n + 1 => (graftMirrorSequence M F n).graft (F n)

namespace MirroredSequence

/-- All compatibility fields are proved by the already constructed literal
graft, including EVERY value on the entire old skeleton. -/
def ofGrafts {P : Cell} {T : Refinement P} {Q : PlanarCell}
    {e : ↥(range P.circle) ≃ₜ ↥Q.boundary} (M : MirroredTree T Q e)
    (F : ℕ → ∀ D : Cell, Refinement D) : MirroredSequence P Q e where
  tree := graftTreeSequence T F
  mirror := fun n => (graftMirrorSequence M F n).toCover
  parent := fun n => graftParentIndex (graftTreeSequence T F n) (F n)
  actual_parent := fun n => graft_actual_parent_closed_subset (graftTreeSequence T F n) (F n)
  reference_parent := fun n => (graftMirrorSequence M F n).graft_reference_parent_closed_subset (F n)
  seam_subset := fun n => (graftTreeSequence T F n).seams_subset_graft (F n)
  whole_seams_agree := fun n => (graftMirrorSequence M F n).whole_seams_graft_agree (F n)

variable {P : Cell} {Q : PlanarCell} {e : ↥(range P.circle) ≃ₜ ↥Q.boundary}
  (D : MirroredSequence P Q e)

def actualCell (n : ℕ) (i : LeafIndex (D.tree n)) : Set P.closed :=
  Subtype.val ⁻¹' (sourceLeaf (D.tree n) i).closed

def referenceCell (n : ℕ) (i : LeafIndex (D.tree n)) : Set Q.closed :=
  Subtype.val ⁻¹' ((D.mirror n).referenceLeaf i).closed

theorem actualCell_closed (n : ℕ) (i : LeafIndex (D.tree n)) :
    IsClosed (D.actualCell n i) :=
  (sourceLeaf (D.tree n) i).closed_isClosed.preimage continuous_subtype_val

theorem referenceCell_closed (n : ℕ) (i : LeafIndex (D.tree n)) :
    IsClosed (D.referenceCell n i) :=
  ((D.mirror n).referenceLeaf i).closed_isClosed.preimage continuous_subtype_val

theorem actualCell_nonempty (n : ℕ) (i : LeafIndex (D.tree n)) :
    (D.actualCell n i).Nonempty := by
  obtain ⟨x,hx⟩ := (sourceLeaf (D.tree n) i).closed_nonempty
  exact ⟨⟨x,sourceLeaf_closed_subset (D.tree n) i hx⟩,hx⟩

theorem referenceCell_nonempty (n : ℕ) (i : LeafIndex (D.tree n)) :
    (D.referenceCell n i).Nonempty := by
  obtain ⟨x,hx⟩ := ((D.mirror n).referenceLeaf i).closed_nonempty
  exact ⟨⟨x,(D.mirror n).leaf_closed_subset i hx⟩,hx⟩

theorem actualCell_cover (n : ℕ) (x : P.closed) :
    ∃ i, x ∈ D.actualCell n i :=
  (sourceLeaf_closed_cover (D.tree n) (x : BoundarySpace)).mp x.property

theorem referenceCell_cover (n : ℕ) (y : Q.closed) :
    ∃ i, y ∈ D.referenceCell n i :=
  ((D.mirror n).closed_cover (y : Schoenflies.Plane)).mp y.property

theorem actualCell_inter_nonempty_iff (n : ℕ) (i j : LeafIndex (D.tree n)) :
    (D.actualCell n i ∩ D.actualCell n j).Nonempty ↔
      ((sourceLeaf (D.tree n) i).closed ∩ (sourceLeaf (D.tree n) j).closed).Nonempty := by
  constructor
  · rintro ⟨x,hxi,hxj⟩
    exact ⟨(x : BoundarySpace),hxi,hxj⟩
  · rintro ⟨x,hxi,hxj⟩
    exact ⟨⟨x,sourceLeaf_closed_subset (D.tree n) i hxi⟩,hxi,hxj⟩

theorem referenceCell_inter_nonempty_iff (n : ℕ) (i j : LeafIndex (D.tree n)) :
    (D.referenceCell n i ∩ D.referenceCell n j).Nonempty ↔
      (((D.mirror n).referenceLeaf i).closed ∩ ((D.mirror n).referenceLeaf j).closed).Nonempty := by
  constructor
  · rintro ⟨x,hxi,hxj⟩
    exact ⟨(x : Schoenflies.Plane),hxi,hxj⟩
  · rintro ⟨x,hxi,hxj⟩
    exact ⟨⟨x,(D.mirror n).leaf_closed_subset i hxi⟩,hxi,hxj⟩

theorem incidence_iff (n : ℕ) (i j : LeafIndex (D.tree n)) :
    (D.actualCell n i ∩ D.actualCell n j).Nonempty ↔
      (D.referenceCell n i ∩ D.referenceCell n j).Nonempty :=
  (D.actualCell_inter_nonempty_iff n i j).trans
    (((D.mirror n).incidence_iff i j).trans (D.referenceCell_inter_nonempty_iff n i j).symm)

/-- Even boundary points incident to multiple leaves have a genuinely
matched complete closed-leaf pair at each level. -/
theorem whole_boundary_mem_pair (n : ℕ) (a : ↥(range P.circle)) :
    ∃ i : LeafIndex (D.tree n),
      (a : BoundarySpace) ∈ (sourceLeaf (D.tree n) i).closed ∧
      (e a : Schoenflies.Plane) ∈ ((D.mirror n).referenceLeaf i).closed := by
  obtain ⟨i,hi⟩ := (sourceLeaf_closed_cover (D.tree n) (a : BoundarySpace)).mp
    (R148CellBridges.circle_subset_closed P a.property)
  have hn : (a : BoundarySpace) ∉ (sourceLeaf (D.tree n) i).inside := fun ha =>
    disjoint_left.mp (R148CellBridges.circle_not_inside P) a.property
      (sourceLeaf_inside_subset (D.tree n) i ha)
  have hb : (a : BoundarySpace) ∈ range (sourceLeaf (D.tree n) i).circle :=
    (sourceLeaf (D.tree n) i).inside_frontier ▸
      ((closure_eq_self_union_frontier (s := (sourceLeaf (D.tree n) i).inside)).subset hi).resolve_left hn
  have hbs : (a : BoundarySpace) ∈ (D.tree n).seams := (D.tree n).circle_subset_seams a.property
  have hr : ((D.mirror n).skeletonHomeomorph ⟨(a : BoundarySpace),hbs⟩ :
      Schoenflies.Plane) ∈ ((D.mirror n).referenceLeaf i).boundary :=
    ((D.mirror n).leaf_boundary_mem_iff i ⟨(a : BoundarySpace),hbs⟩).mp hb
  rw [(D.mirror n).parent_agree a] at hr
  exact ⟨i,hi,((D.mirror n).referenceLeaf i).boundary_subset_closed hr⟩

/-- Derived paired covers: the caller supplies only quantitative whole-leaf
mesh bounds, not covers, incidence, parents, or an interior map. -/
def toPairedCovers (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hlim : Tendsto ε atTop (𝓝 0))
    (ha : ∀ n, closedMeshBound (D.tree n) (ε n))
    (hr : ∀ n i (x y : Schoenflies.Plane),
      x ∈ ((D.mirror n).referenceLeaf i).closed →
      y ∈ ((D.mirror n).referenceLeaf i).closed → dist x y ≤ ε n) :
    PairedFiniteClosedCovers P.closed Q.closed (fun n => LeafIndex (D.tree n)) where
  leftCell := D.actualCell
  rightCell := D.referenceCell
  left_closed := D.actualCell_closed
  right_closed := D.referenceCell_closed
  left_nonempty := D.actualCell_nonempty
  right_nonempty := D.referenceCell_nonempty
  left_cover := D.actualCell_cover
  right_cover := D.referenceCell_cover
  parent := fun n i => ⟨D.parent n i,fun _ hx => D.actual_parent n i hx,
    fun _ hy => D.reference_parent n i hy⟩
  incidence_to_right := fun n i j => (D.incidence_iff n i j).mp
  incidence_to_left := fun n i j => (D.incidence_iff n i j).mpr
  mesh := ε
  mesh_pos := hε
  mesh_tendsto := hlim
  left_mesh := fun n i x y hx hy =>
    (ha n (sourceLeaf (D.tree n) i) (sourceLeaf_mem (D.tree n) i)
      (x : BoundarySpace) hx (y : BoundarySpace) hy).le
  right_mesh := fun n i x y hx hy => hr n i (x : Schoenflies.Plane) (y : Schoenflies.Plane) hx hy

local instance actualClosed_compactSpace (P : Cell) : CompactSpace ↥P.closed :=
  isCompact_iff_compactSpace.mp P.closed_isCompact

local instance referenceClosed_compactSpace (Q : PlanarCell) : CompactSpace ↥Q.closed :=
  isCompact_iff_compactSpace.mp Q.closed_isCompact

/-- The resulting whole-domain homeomorphism agrees with EVERY original
boundary value.  Both-sided shrinking remains an explicit hypothesis. -/
theorem exists_homeomorph_extending_whole_boundary (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hlim : Tendsto ε atTop (𝓝 0))
    (ha : ∀ n, closedMeshBound (D.tree n) (ε n))
    (hr : ∀ n i (x y : Schoenflies.Plane),
      x ∈ ((D.mirror n).referenceLeaf i).closed →
      y ∈ ((D.mirror n).referenceLeaf i).closed → dist x y ≤ ε n) :
    ∃ H : P.closed ≃ₜ Q.closed, ∀ a : ↥(range P.circle),
      (H (Set.inclusion (R148CellBridges.circle_subset_closed P) a) : Schoenflies.Plane) =
        (e a : _) := by
  let C := D.toPairedCovers ε hε hlim ha hr
  refine ⟨C.homeomorph,?_⟩
  intro a
  let b : Q.closed := ⟨(e a : Schoenflies.Plane),Q.boundary_subset_closed (e a).property⟩
  change (C.homeomorph (Set.inclusion (R148CellBridges.circle_subset_closed P) a) :
    Schoenflies.Plane) = (b : Schoenflies.Plane)
  apply congrArg (fun z : Q.closed => (z : Schoenflies.Plane))
  apply (C.homeomorph_graph_iff (Set.inclusion (R148CellBridges.circle_subset_closed P) a) b).mp
  intro n
  exact D.whole_boundary_mem_pair n a

end MirroredSequence

/-- Unconditional infinite mirrored continuation with actual dyadic mesh.
No shrinking bound on the reference leaves is asserted or supplied. -/
theorem exists_actual_shrinking_mirrored_sequence {P : Cell} {T : Refinement P}
    {Q : PlanarCell} {e : ↥(range P.circle) ≃ₜ ↥Q.boundary} (M : MirroredTree T Q e) :
    ∃ D : MirroredSequence P Q e,
      (∀ n, closedMeshBound (D.tree n) ((1 / 2 : ℝ) ^ n)) ∧
      ∃ h : T.seams ⊆ (D.tree 0).seams, ∀ x : ↥T.seams,
        ((D.mirror 0).skeletonHomeomorph (Set.inclusion h x) : Schoenflies.Plane) =
          (M.toCover.skeletonHomeomorph x : _) := by
  let F : ℕ → ∀ E : Cell, Refinement E := fun n =>
    leafMeshRefinement ((1 / 2 : ℝ) ^ n) (pow_pos (by norm_num) n)
  have hF (n : ℕ) (E : Cell) : closedMeshBound (F n E) ((1 / 2 : ℝ) ^ n) :=
    leafMeshRefinement_mesh _ _ E
  let M₀ := M.graft (F 0)
  let D := MirroredSequence.ofGrafts M₀ (fun n => F (n + 1))
  refine ⟨D,?_,T.seams_subset_graft (F 0),M.whole_seams_graft_agree (F 0)⟩
  intro n
  cases n with
  | zero => exact graft_closedMeshBound T (F 0) _ (fun E _ => hF 0 E)
  | succ n =>
    exact graft_closedMeshBound (D.tree n) (F (n + 1)) _
      (fun E _ => hF (n + 1) E)

end RauzyN4.R148MirroredClosedCoverSequence
