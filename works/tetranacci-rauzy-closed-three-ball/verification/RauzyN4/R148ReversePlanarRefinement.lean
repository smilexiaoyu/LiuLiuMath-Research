import RauzyN4.R148PrescribedEndpointCrosscuts
import RauzyN4.R148FiniteMirroredCellCovers
import RauzyN4.R148PlanarClosedMesh

/-!
Reverse realization of genuine finite planar refinements.  The caller
supplies the planar refinement and the entire original mother-boundary
map.  Every actual cut and every actual refinement tree is constructed.
Whole child-circle labels are proved from planar theta-graph uniqueness;
the actual split is swapped when necessary to retain the reference order.

No actual closed-domain homeomorphism or planar chart is an input.
-/

noncomputable section
open Set Topology
open DifferentialGeometry.Topology

namespace RauzyN4.R148ReversePlanarRefinement
open R148FiniteJordanProtection R148ProtectedJordanSubdivision
open R148PointSeparatingSubdivision R148PrescribedEndpointCrosscuts
open R148JordanRefinementTree R148MirroredCrosscutBoundaries
open R148FiniteMirroredCellCovers R148PlanarClosedMesh

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option maxRecDepth 6000

theorem planar_split_a_on_parent {Q : PlanarCell} (R : PlanarCutSplit Q) :
    R.a ∈ Q.boundary := (R.parent_meet.symm.subset (Or.inl rfl)).2

theorem planar_split_b_on_parent {Q : PlanarCell} (R : PlanarCutSplit Q) :
    R.b ∈ Q.boundary := (R.parent_meet.symm.subset (Or.inr rfl)).2

/-- The actual theta image and the already specified genuine reference
children are the same complete pair of circles, possibly with exchanged
labels.  This matching is proved, not a caller certificate. -/
theorem reference_children_match_raw
    {P : Cell} {Q : PlanarCell} (R : PlanarCutSplit Q) (S : BinarySplit P)
    (e : ↥(range P.circle) ≃ₜ ↥Q.boundary)
    (d : MirroredCrosscutData P S Q.circle e R.a R.b R.path) :
    (range d.leftCircle = R.left.boundary ∧ range d.rightCircle = R.right.boundary) ∨
      (range d.leftCircle = R.right.boundary ∧ range d.rightCircle = R.left.boundary) := by
  have hK : Schoenflies.IsArcBetween (range R.path) R.a R.b := by
    simpa only [R.path.source,R.path.target] using
      Schoenflies.isArcBetween_range_of_isEmbedding R.embedded.isEmbedding
  have hRUnion : R.left.boundary ∪ R.right.boundary = Q.boundary ∪ range R.path := by
    rw [← R.cut_eq]
    exact R.circle_union
  have hRMeet : R.left.boundary ∩ R.right.boundary = range R.path := by
    rw [← R.cut_eq]
    exact R.circle_meet
  have hpieces := jordan_pair_in_theta hK d.cutPair R.parent_meet
    R.left.jordan R.right.jordan hRUnion hRMeet
  rcases d.paired_circles with ⟨hD₀,hD₁⟩ | ⟨hD₀,hD₁⟩ <;>
    rcases hpieces with ⟨hR₀,hR₁⟩ | ⟨hR₀,hR₁⟩
  · exact Or.inl ⟨hD₀.trans hR₀.symm,hD₁.trans hR₁.symm⟩
  · exact Or.inr ⟨hD₀.trans hR₁.symm,hD₁.trans hR₀.symm⟩
  · exact Or.inr ⟨hD₀.trans hR₁.symm,hD₁.trans hR₀.symm⟩
  · exact Or.inl ⟨hD₀.trans hR₀.symm,hD₁.trans hR₁.symm⟩

/-- The output one-split correspondence has the supplied reference split
as its literal target.  Every whole cut parameter and both entire child
boundaries are matched in the prescribed left/right order. -/
structure ReverseSplitData (P : Cell) (Q : PlanarCell)
    (R : PlanarCutSplit Q) (e : ↥(range P.circle) ≃ₜ ↥Q.boundary) where
  split : BinarySplit P
  graphHomeomorph : ↥(range P.circle ∪ range split.cut) ≃ₜ ↥(Q.boundary ∪ R.cut)
  parent_agree : ∀ x : ↥(range P.circle),
    (graphHomeomorph (Set.inclusion subset_union_left x) : Schoenflies.Plane) = (e x : _)
  cut_agree : ∀ t : unitInterval,
    (graphHomeomorph ⟨split.cut t,Or.inr (mem_range_self t)⟩ : Schoenflies.Plane) = R.path t
  leftBoundary : ↥(range split.left.circle) ≃ₜ ↥R.left.boundary
  rightBoundary : ↥(range split.right.circle) ≃ₜ ↥R.right.boundary
  left_agree : ∀ x : ↥(range split.left.circle),
    (graphHomeomorph (Set.inclusion (split_left_circle_in_graph split) x) : Schoenflies.Plane) =
      (leftBoundary x : _)
  right_agree : ∀ x : ↥(range split.right.circle),
    (graphHomeomorph (Set.inclusion (split_right_circle_in_graph split) x) : Schoenflies.Plane) =
      (rightBoundary x : _)

namespace ReverseSplitData

def toMirroredSplit {P : Cell} {Q : PlanarCell} {R : PlanarCutSplit Q}
    {e : ↥(range P.circle) ≃ₜ ↥Q.boundary} (D : ReverseSplitData P Q R e) :
    MirroredSplit D.split Q e where
  target := R.toPlanarSplit
  graphHomeomorph := D.graphHomeomorph
  parent_agree := D.parent_agree
  leftBoundary := D.leftBoundary
  rightBoundary := D.rightBoundary
  left_agree := D.left_agree
  right_agree := D.right_agree

/-- Internal whole-image restriction after the actual geometric matching
has already been proved. -/
def ofWholeImages {P : Cell} {Q : PlanarCell} (R : PlanarCutSplit Q)
    (e : ↥(range P.circle) ≃ₜ ↥Q.boundary) (S : BinarySplit P)
    (H : ↥(range P.circle ∪ range S.cut) ≃ₜ ↥(Q.boundary ∪ R.cut))
    (hP : ∀ x : ↥(range P.circle),
      (H (Set.inclusion subset_union_left x) : Schoenflies.Plane) = (e x : _))
    (hK : ∀ t : unitInterval,
      (H ⟨S.cut t,Or.inr (mem_range_self t)⟩ : Schoenflies.Plane) = R.path t)
    (hL : carrierImage H (range S.left.circle) = R.left.boundary)
    (hR : carrierImage H (range S.right.circle) = R.right.boundary) :
    ReverseSplitData P Q R e :=
  let hLb : R.left.boundary ⊆ Q.boundary ∪ R.cut :=
    subset_union_left.trans R.circle_union.subset
  let hRb : R.right.boundary ⊆ Q.boundary ∪ R.cut :=
    subset_union_right.trans R.circle_union.subset
  let eL := restrictHomeomorph H (range S.left.circle) R.left.boundary
    (split_left_circle_in_graph S) hLb (mem_iff_of_carrierImage H _ _ hL)
  let eR := restrictHomeomorph H (range S.right.circle) R.right.boundary
    (split_right_circle_in_graph S) hRb (mem_iff_of_carrierImage H _ _ hR)
  { split := S, graphHomeomorph := H, parent_agree := hP, cut_agree := hK
    leftBoundary := eL, rightBoundary := eR
    left_agree := fun _ => rfl, right_agree := fun _ => rfl }

end ReverseSplitData

/-- Construct an actual split from a genuine specified planar split and
the whole mother-boundary map.  The actual endpoint split theorem supplies
the whole actual cut; theta uniqueness supplies the whole child matching.
If the labels are exchanged, swap the actual split, keeping its cut and
ordered endpoints unchanged. -/
theorem exists_reverse_split (P : Cell) (Q : PlanarCell) (R : PlanarCutSplit Q)
    (e : ↥(range P.circle) ≃ₜ ↥Q.boundary) : Nonempty (ReverseSplitData P Q R e) := by
  let xa : ↥(range P.circle) := e.symm ⟨R.a,planar_split_a_on_parent R⟩
  let xb : ↥(range P.circle) := e.symm ⟨R.b,planar_split_b_on_parent R⟩
  have hab : (xa : BoundarySpace) ≠ (xb : BoundarySpace) := by
    intro he
    apply R.distinct
    exact congrArg Subtype.val (e.symm.injective (Subtype.ext he))
  obtain ⟨S,hSa,hSb⟩ := exists_prescribed_endpoint_split P
    (xa : BoundarySpace) (xb : BoundarySpace) xa.property xb.property hab
  have hea : (e ⟨S.a,split_a_on_parent S⟩ : Schoenflies.Plane) = R.a := by
    have he : (⟨S.a,split_a_on_parent S⟩ : ↥(range P.circle)) = xa := Subtype.ext hSa
    rw [he]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨R.a,planar_split_a_on_parent R⟩)
  have heb : (e ⟨S.b,split_b_on_parent S⟩ : Schoenflies.Plane) = R.b := by
    have he : (⟨S.b,split_b_on_parent S⟩ : ↥(range P.circle)) = xb := Subtype.ext hSb
    rw [he]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨R.b,planar_split_b_on_parent R⟩)
  obtain ⟨d⟩ := exists_mirrored_crosscut_boundaries P S Q.circle Q.embedded e
    R.a R.b R.path R.embedded hea heb R.interior_in
  have hTarget : range Q.circle ∪ range R.path = Q.boundary ∪ R.cut := by
    rw [R.cut_eq]
    rfl
  let H : ↥(range P.circle ∪ range S.cut) ≃ₜ ↥(Q.boundary ∪ R.cut) :=
    d.graphHomeomorph.trans (Homeomorph.setCongr hTarget)
  have hP : ∀ x : ↥(range P.circle),
      (H (Set.inclusion subset_union_left x) : Schoenflies.Plane) = (e x : _) :=
    fun x => congrArg Subtype.val (d.parent_eq x)
  have hK : ∀ t : unitInterval,
      (H ⟨S.cut t,Or.inr (mem_range_self t)⟩ : Schoenflies.Plane) = R.path t :=
    fun t => congrArg Subtype.val (d.cut_eq t)
  rcases reference_children_match_raw R S e d with ⟨hL,hR⟩ | ⟨hL,hR⟩
  · have hiL : carrierImage H (range S.left.circle) = R.left.boundary :=
      d.leftImage.trans hL
    have hiR : carrierImage H (range S.right.circle) = R.right.boundary :=
      d.rightImage.trans hR
    exact ⟨ReverseSplitData.ofWholeImages R e S H hP hK hiL hiR⟩
  · have hiL : carrierImage H (range (swap S).left.circle) = R.left.boundary :=
      d.rightImage.trans hR
    have hiR : carrierImage H (range (swap S).right.circle) = R.right.boundary :=
      d.leftImage.trans hL
    exact ⟨ReverseSplitData.ofWholeImages R e (swap S) H hP hK hiL hiR⟩

/-! Recursive realization, with reference leaves indexed by real branches. -/

abbrev ReferenceLeafIndex {Q : PlanarCell} : PlanarRefinement Q → Type
  | .leaf _ => PUnit
  | .node _ L R => ReferenceLeafIndex L ⊕ ReferenceLeafIndex R

def referenceLeaf {Q : PlanarCell} :
    (U : PlanarRefinement Q) → ReferenceLeafIndex U → PlanarCell
  | .leaf Q,_ => Q
  | .node _ L R,i => Sum.elim (referenceLeaf L) (referenceLeaf R) i

theorem referenceLeaf_mem {Q : PlanarCell} (U : PlanarRefinement Q) :
    ∀ i : ReferenceLeafIndex U, referenceLeaf U i ∈ U.leaves := by
  induction U with
  | leaf Q => intro i; exact List.mem_singleton.mpr rfl
  | node S L R ihL ihR =>
    rintro (i | i)
    · exact List.mem_append.mpr (Or.inl (ihL i))
    · exact List.mem_append.mpr (Or.inr (ihR i))

theorem reference_circle_subset_seams {Q : PlanarCell} (U : PlanarRefinement Q) :
    Q.boundary ⊆ U.seams := by
  induction U with
  | leaf Q => exact Subset.rfl
  | node S L R ihL ihR =>
    intro z hz
    rcases S.circle_union.symm.subset (Or.inl hz) with hL | hR
    · exact Or.inr (Or.inl (ihL hL))
    · exact Or.inr (Or.inr (ihR hR))

theorem reference_node_seams_eq {Q : PlanarCell} (S : PlanarCutSplit Q)
    (L : PlanarRefinement S.left) (R : PlanarRefinement S.right) :
    (PlanarRefinement.node S L R).seams = L.seams ∪ R.seams := by
  have hcutL : S.cut ⊆ L.seams :=
    (S.circle_meet.symm.subset.trans inter_subset_left).trans (reference_circle_subset_seams L)
  apply Subset.antisymm
  · rintro z (hz | hz)
    · exact Or.inl (hcutL hz)
    · exact hz
  · exact subset_union_right

/-- Constructed actual tree, together with its saved entire finite mirror
and exact reference leaf/skeleton identities. -/
structure ReverseRefinementData {Q : PlanarCell} (U : PlanarRefinement Q)
    (P : Cell) (e : ↥(range P.circle) ≃ₜ ↥Q.boundary) where
  actualTree : Refinement P
  mirroring : MirroredTree actualTree Q e
  leafIndex : LeafIndex actualTree ≃ ReferenceLeafIndex U
  reference_leaf_eq : ∀ i,
    mirroring.toCover.referenceLeaf i = referenceLeaf U (leafIndex i)
  skeleton_eq : mirroring.toCover.skeleton = U.seams

/-- Realize an arbitrary genuine finite planar reference tree by a newly
constructed actual refinement.  No actual cuts, tree, child matching, or
finite incidence certificate is supplied. -/
theorem exists_reverse_refinement {Q : PlanarCell} (U : PlanarRefinement Q) :
    ∀ (P : Cell) (e : ↥(range P.circle) ≃ₜ ↥Q.boundary),
      Nonempty (ReverseRefinementData U P e) := by
  induction U with
  | leaf Q =>
    intro P e
    exact ⟨{
      actualTree := Refinement.leaf P
      mirroring := MirroredTree.leaf P Q e
      leafIndex := Equiv.refl PUnit
      reference_leaf_eq := fun _ => rfl
      skeleton_eq := rfl }⟩
  | node S L R ihL ihR =>
    intro P e
    obtain ⟨D⟩ := exists_reverse_split P _ S e
    obtain ⟨DL⟩ := ihL D.split.left D.leftBoundary
    obtain ⟨DR⟩ := ihR D.split.right D.rightBoundary
    refine ⟨{
      actualTree := Refinement.node D.split DL.actualTree DR.actualTree
      mirroring := MirroredTree.node D.toMirroredSplit DL.mirroring DR.mirroring
      leafIndex := Equiv.sumCongr DL.leafIndex DR.leafIndex
      reference_leaf_eq := ?_
      skeleton_eq := ?_ }⟩
    · rintro (i | i)
      · exact DL.reference_leaf_eq i
      · exact DR.reference_leaf_eq i
    · change DL.mirroring.toCover.skeleton ∪ DR.mirroring.toCover.skeleton = _
      rw [DL.skeleton_eq,DR.skeleton_eq,reference_node_seams_eq]

namespace ReverseRefinementData

def skeletonHomeomorph {Q : PlanarCell} {U : PlanarRefinement Q} {P : Cell}
    {e : ↥(range P.circle) ≃ₜ ↥Q.boundary} (D : ReverseRefinementData U P e) :
    ↥D.actualTree.seams ≃ₜ ↥U.seams :=
  D.mirroring.toCover.skeletonHomeomorph.trans (Homeomorph.setCongr D.skeleton_eq)

theorem whole_boundary_agree {Q : PlanarCell} {U : PlanarRefinement Q} {P : Cell}
    {e : ↥(range P.circle) ≃ₜ ↥Q.boundary} (D : ReverseRefinementData U P e)
    (x : ↥(range P.circle)) :
    (D.skeletonHomeomorph (Set.inclusion D.actualTree.circle_subset_seams x) :
      Schoenflies.Plane) = (e x : _) := D.mirroring.toCover.parent_agree x

theorem incidence_iff {Q : PlanarCell} {U : PlanarRefinement Q} {P : Cell}
    {e : ↥(range P.circle) ≃ₜ ↥Q.boundary} (D : ReverseRefinementData U P e)
    (i j : LeafIndex D.actualTree) :
    ((sourceLeaf D.actualTree i).closed ∩ (sourceLeaf D.actualTree j).closed).Nonempty ↔
      ((referenceLeaf U (D.leafIndex i)).closed ∩
        (referenceLeaf U (D.leafIndex j)).closed).Nonempty := by
  have hh := D.mirroring.toCover.incidence_iff i j
  rw [D.reference_leaf_eq i,D.reference_leaf_eq j] at hh
  exact hh

theorem whole_closed_inter_image {Q : PlanarCell} {U : PlanarRefinement Q} {P : Cell}
    {e : ↥(range P.circle) ≃ₜ ↥Q.boundary} (D : ReverseRefinementData U P e)
    (i j : LeafIndex D.actualTree) (hij : i ≠ j) :
    carrierImage D.skeletonHomeomorph
      ((sourceLeaf D.actualTree i).closed ∩ (sourceLeaf D.actualTree j).closed) =
      (referenceLeaf U (D.leafIndex i)).closed ∩
        (referenceLeaf U (D.leafIndex j)).closed := by
  have hh := D.mirroring.toCover.whole_closed_inter_image i j hij
  rw [D.reference_leaf_eq i,D.reference_leaf_eq j] at hh
  exact hh

end ReverseRefinementData

/-! Extend an existing finite mirror only inside its genuine leaves. -/

/-- An actual structural extension which keeps every already constructed
one-split correspondence.  Leaf extensions may be supplied by the newly
proved reverse finite realization. -/
inductive MirroredExtension : {P : Cell} → {T T' : Refinement P} → {Q : PlanarCell} →
    {e : ↥(range P.circle) ≃ₜ ↥Q.boundary} →
    MirroredTree T Q e → MirroredTree T' Q e → Type
  | leaf (P : Cell) (Q : PlanarCell) (e : ↥(range P.circle) ≃ₜ ↥Q.boundary)
      {T' : Refinement P} (N : MirroredTree T' Q e) :
      MirroredExtension (MirroredTree.leaf P Q e) N
  | node {P : Cell} {S : BinarySplit P}
      {L₀ : Refinement S.left} {R₀ : Refinement S.right}
      {L₁ : Refinement S.left} {R₁ : Refinement S.right} {Q : PlanarCell}
      {e : ↥(range P.circle) ≃ₜ ↥Q.boundary} (M : MirroredSplit S Q e)
      {ML₀ : MirroredTree L₀ M.target.left M.leftBoundary}
      {MR₀ : MirroredTree R₀ M.target.right M.rightBoundary}
      {ML₁ : MirroredTree L₁ M.target.left M.leftBoundary}
      {MR₁ : MirroredTree R₁ M.target.right M.rightBoundary}
      (left : MirroredExtension ML₀ ML₁) (right : MirroredExtension MR₀ MR₁) :
      MirroredExtension (MirroredTree.node M ML₀ MR₀) (MirroredTree.node M ML₁ MR₁)

namespace MirroredExtension

/-- The common actual/reference old structural parent of a new leaf. -/
def parentIndex : {P : Cell} → {T T' : Refinement P} → {Q : PlanarCell} →
    {e : ↥(range P.circle) ≃ₜ ↥Q.boundary} →
    {M : MirroredTree T Q e} → {N : MirroredTree T' Q e} →
    MirroredExtension M N → LeafIndex T' → LeafIndex T
  | _,_,_,_,_,_,_,.leaf _ _ _ _,_ => PUnit.unit
  | _,_,_,_,_,_,_,.node _ left right,i =>
    Sum.elim (fun j => Sum.inl (left.parentIndex j))
      (fun j => Sum.inr (right.parentIndex j)) i

/-- The actual-directed literal graft is also an extension in this same
relation, so actual- and reference-directed steps can share one interface. -/
def ofGraft : {P : Cell} → {T : Refinement P} → {Q : PlanarCell} →
    {e : ↥(range P.circle) ≃ₜ ↥Q.boundary} → (M : MirroredTree T Q e) →
    (f : ∀ D : Cell, Refinement D) → MirroredExtension M (M.graft f)
  | _,_,_,_,.leaf P Q e,f => .leaf P Q e ((MirroredTree.leaf P Q e).graft f)
  | _,_,_,_,.node M left right,f => .node M (ofGraft left f) (ofGraft right f)

theorem actual_seams_subset {P : Cell} {T T' : Refinement P} {Q : PlanarCell}
    {e : ↥(range P.circle) ≃ₜ ↥Q.boundary} {M : MirroredTree T Q e}
    {N : MirroredTree T' Q e} (E : MirroredExtension M N) : T.seams ⊆ T'.seams := by
  induction E with
  | leaf P Q e N => exact Refinement.circle_subset_seams _
  | node M EL ER ihL ihR =>
    exact union_subset_union Subset.rfl (union_subset_union ihL ihR)

theorem reference_skeleton_subset {P : Cell} {T T' : Refinement P} {Q : PlanarCell}
    {e : ↥(range P.circle) ≃ₜ ↥Q.boundary} {M : MirroredTree T Q e}
    {N : MirroredTree T' Q e} (E : MirroredExtension M N) :
    M.toCover.skeleton ⊆ N.toCover.skeleton := by
  induction E with
  | leaf P Q e N => exact N.toCover.boundary_subset_skeleton
  | node M EL ER ihL ihR => exact union_subset_union ihL ihR

/-- Every point of the entire previous actual skeleton keeps exactly its
previous reference image, including all previously shared seams. -/
theorem whole_old_seams_agree {P : Cell} {T T' : Refinement P} {Q : PlanarCell}
    {e : ↥(range P.circle) ≃ₜ ↥Q.boundary} {M : MirroredTree T Q e}
    {N : MirroredTree T' Q e} (E : MirroredExtension M N) : ∀ x : ↥T.seams,
    (N.toCover.skeletonHomeomorph (Set.inclusion E.actual_seams_subset x) : Schoenflies.Plane) =
      (M.toCover.skeletonHomeomorph x : _) := by
  induction E with
  | leaf P Q e N => intro x; exact N.toCover.parent_agree x
  | @node P S L₀ R₀ L₁ R₁ Q e M ML₀ MR₀ ML₁ MR₁ EL ER ihL ihR =>
    intro x
    rcases (node_seams_eq S L₀ R₀).subset x.property with hxL | hxR
    · let xL : ↥L₀.seams := ⟨(x : BoundarySpace),hxL⟩
      exact (FiniteMirroredCover.node_left_agree M ML₁.toCover MR₁.toCover
        (Set.inclusion EL.actual_seams_subset xL)).trans
        ((ihL xL).trans (FiniteMirroredCover.node_left_agree M ML₀.toCover MR₀.toCover xL).symm)
    · let xR : ↥R₀.seams := ⟨(x : BoundarySpace),hxR⟩
      exact (FiniteMirroredCover.node_right_agree M ML₁.toCover MR₁.toCover
        (Set.inclusion ER.actual_seams_subset xR)).trans
        ((ihR xR).trans (FiniteMirroredCover.node_right_agree M ML₀.toCover MR₀.toCover xR).symm)

theorem actual_parent_closed_subset {P : Cell} {T T' : Refinement P} {Q : PlanarCell}
    {e : ↥(range P.circle) ≃ₜ ↥Q.boundary} {M : MirroredTree T Q e}
    {N : MirroredTree T' Q e} (E : MirroredExtension M N) : ∀ i : LeafIndex T',
    (sourceLeaf T' i).closed ⊆ (sourceLeaf T (E.parentIndex i)).closed := by
  induction E with
  | leaf P Q e N => intro i; exact sourceLeaf_closed_subset _ i
  | node M EL ER ihL ihR =>
    rintro (i | i)
    · exact ihL i
    · exact ihR i

theorem reference_parent_closed_subset {P : Cell} {T T' : Refinement P} {Q : PlanarCell}
    {e : ↥(range P.circle) ≃ₜ ↥Q.boundary} {M : MirroredTree T Q e}
    {N : MirroredTree T' Q e} (E : MirroredExtension M N) : ∀ i : LeafIndex T',
    (N.toCover.referenceLeaf i).closed ⊆ (M.toCover.referenceLeaf (E.parentIndex i)).closed := by
  induction E with
  | leaf P Q e N => intro i; exact N.toCover.leaf_closed_subset i
  | node M EL ER ihL ihR =>
    rintro (i | i)
    · exact ihL i
    · exact ihR i

/-- The constructed structural relation entails the accepted actual
whole-cell refinement compatibility, with no independent parent choice. -/
theorem actual_extends {P : Cell} {T T' : Refinement P} {Q : PlanarCell}
    {e : ↥(range P.circle) ≃ₜ ↥Q.boundary} {M : MirroredTree T Q e}
    {N : MirroredTree T' Q e} (E : MirroredExtension M N) : Refinement.Extends T T' := by
  refine ⟨E.actual_seams_subset,?_⟩
  intro D hD
  obtain ⟨i,hi⟩ := exists_sourceLeaf_of_mem T' hD
  refine ⟨sourceLeaf T (E.parentIndex i),sourceLeaf_mem T (E.parentIndex i),?_⟩
  simpa only [hi] using E.actual_parent_closed_subset i

end MirroredExtension

/-- Reverse-realize a specified genuine planar refinement in EACH current
reference leaf.  The common parent address records which true reference
refinement supplied every new whole closed leaf. -/
structure ReverseGraftData {P : Cell} {T : Refinement P} {Q : PlanarCell}
    {e : ↥(range P.circle) ≃ₜ ↥Q.boundary} (M : MirroredTree T Q e)
    (U : ∀ i : LeafIndex T, PlanarRefinement (M.toCover.referenceLeaf i)) where
  actualTree : Refinement P
  mirroring : MirroredTree actualTree Q e
  extension : MirroredExtension M mirroring
  referenceIndex : ∀ i : LeafIndex actualTree, ReferenceLeafIndex (U (extension.parentIndex i))
  reference_leaf_eq : ∀ i,
    mirroring.toCover.referenceLeaf i =
      referenceLeaf (U (extension.parentIndex i)) (referenceIndex i)

/-- A finite reference-driven step on all current leaves constructs every
actual descendant tree and retains the old actual cuts and whole old map.
The reference refinements are genuine trees, not cover/incidence certificates. -/
theorem exists_reverse_graft {P : Cell} {T : Refinement P} {Q : PlanarCell}
    {e : ↥(range P.circle) ≃ₜ ↥Q.boundary} (M : MirroredTree T Q e) :
    ∀ U : (∀ i : LeafIndex T, PlanarRefinement (M.toCover.referenceLeaf i)),
      Nonempty (ReverseGraftData M U) := by
  induction M with
  | leaf P Q e =>
    intro U
    obtain ⟨D⟩ := exists_reverse_refinement (U PUnit.unit) P e
    exact ⟨{
      actualTree := D.actualTree
      mirroring := D.mirroring
      extension := MirroredExtension.leaf P Q e D.mirroring
      referenceIndex := D.leafIndex
      reference_leaf_eq := D.reference_leaf_eq }⟩
  | @node P S L R Q e M ML MR ihL ihR =>
    intro U
    obtain ⟨DL⟩ := ihL (fun i => U (Sum.inl i))
    obtain ⟨DR⟩ := ihR (fun i => U (Sum.inr i))
    refine ⟨{
      actualTree := Refinement.node S DL.actualTree DR.actualTree
      mirroring := MirroredTree.node M DL.mirroring DR.mirroring
      extension := MirroredExtension.node M DL.extension DR.extension
      referenceIndex := ?_
      reference_leaf_eq := ?_ }⟩
    · rintro (i | i)
      · exact DL.referenceIndex i
      · exact DR.referenceIndex i
    · rintro (i | i)
      · exact DL.reference_leaf_eq i
      · exact DR.reference_leaf_eq i

/-! Whole mesh transfer for the finite reference-driven step. -/

def PlanarWholeClosedMesh {Q : PlanarCell} (U : PlanarRefinement Q) (ε : ℝ) : Prop :=
  ∀ i : ReferenceLeafIndex U, ∀ x ∈ (referenceLeaf U i).closed,
    ∀ y ∈ (referenceLeaf U i).closed, dist x y < ε

namespace ReverseGraftData

/-- Both whole closed-cell incidence directions remain valid across all
new leaves, including leaves coming from different old parents. -/
theorem incidence_iff {P : Cell} {T : Refinement P} {Q : PlanarCell}
    {e : ↥(range P.circle) ≃ₜ ↥Q.boundary} {M : MirroredTree T Q e}
    {U : ∀ i : LeafIndex T, PlanarRefinement (M.toCover.referenceLeaf i)}
    (D : ReverseGraftData M U) (i j : LeafIndex D.actualTree) :
    ((sourceLeaf D.actualTree i).closed ∩ (sourceLeaf D.actualTree j).closed).Nonempty ↔
      ((referenceLeaf (U (D.extension.parentIndex i)) (D.referenceIndex i)).closed ∩
        (referenceLeaf (U (D.extension.parentIndex j)) (D.referenceIndex j)).closed).Nonempty := by
  have hh := D.mirroring.toCover.incidence_iff i j
  rw [D.reference_leaf_eq i,D.reference_leaf_eq j] at hh
  exact hh

/-- Reference mesh is inherited from the genuine supplied planar trees,
not asserted by the abstract mirroring process. -/
theorem reference_mesh {P : Cell} {T : Refinement P} {Q : PlanarCell}
    {e : ↥(range P.circle) ≃ₜ ↥Q.boundary} {M : MirroredTree T Q e}
    {U : ∀ i : LeafIndex T, PlanarRefinement (M.toCover.referenceLeaf i)}
    (D : ReverseGraftData M U) (ε : ℝ) (hU : ∀ i, PlanarWholeClosedMesh (U i) ε) :
    ∀ i : LeafIndex D.actualTree, ∀ x ∈ (D.mirroring.toCover.referenceLeaf i).closed,
      ∀ y ∈ (D.mirroring.toCover.referenceLeaf i).closed, dist x y < ε := by
  intro i x hx y hy
  rw [D.reference_leaf_eq i] at hx hy
  exact hU (D.extension.parentIndex i) (D.referenceIndex i) x hx y hy

/-- Whole actual closed-child containment retains the actual mesh already
obtained by the preceding actual-directed step. -/
theorem actual_mesh_preserved {P : Cell} {T : Refinement P} {Q : PlanarCell}
    {e : ↥(range P.circle) ≃ₜ ↥Q.boundary} {M : MirroredTree T Q e}
    {U : ∀ i : LeafIndex T, PlanarRefinement (M.toCover.referenceLeaf i)}
    (D : ReverseGraftData M U) (ε : ℝ)
    (hT : ∀ i : LeafIndex T, ∀ x ∈ (sourceLeaf T i).closed,
      ∀ y ∈ (sourceLeaf T i).closed, dist x y < ε) :
    ∀ i : LeafIndex D.actualTree, ∀ x ∈ (sourceLeaf D.actualTree i).closed,
      ∀ y ∈ (sourceLeaf D.actualTree i).closed, dist x y < ε := by
  intro i x hx y hy
  exact hT (D.extension.parentIndex i) x (D.extension.actual_parent_closed_subset i hx)
    y (D.extension.actual_parent_closed_subset i hy)

/-- Both whole closed meshes are small after a genuine reference-driven
finite step, provided the previous actual mesh and the supplied planar
tree meshes are small.  This is a finite transfer theorem, not an assumed
or constructed infinite paired cover certificate. -/
theorem both_mesh {P : Cell} {T : Refinement P} {Q : PlanarCell}
    {e : ↥(range P.circle) ≃ₜ ↥Q.boundary} {M : MirroredTree T Q e}
    {U : ∀ i : LeafIndex T, PlanarRefinement (M.toCover.referenceLeaf i)}
    (D : ReverseGraftData M U) (ε : ℝ)
    (hT : ∀ i : LeafIndex T, ∀ x ∈ (sourceLeaf T i).closed,
      ∀ y ∈ (sourceLeaf T i).closed, dist x y < ε)
    (hU : ∀ i, PlanarWholeClosedMesh (U i) ε) :
    (∀ i : LeafIndex D.actualTree, ∀ x ∈ (sourceLeaf D.actualTree i).closed,
      ∀ y ∈ (sourceLeaf D.actualTree i).closed, dist x y < ε) ∧
    (∀ i : LeafIndex D.actualTree, ∀ x ∈ (D.mirroring.toCover.referenceLeaf i).closed,
      ∀ y ∈ (D.mirroring.toCover.referenceLeaf i).closed, dist x y < ε) :=
  ⟨D.actual_mesh_preserved ε hT,D.reference_mesh ε hU⟩

end ReverseGraftData

/-- Construct the genuinely small reference refinements internally, then
reverse-realize them inside every current leaf.  There is no supplied
reference mesh or reference cover certificate in this theorem. -/
theorem exists_reverse_closed_mesh_step {P : Cell} {T : Refinement P} {Q : PlanarCell}
    {e : ↥(range P.circle) ≃ₜ ↥Q.boundary} (M : MirroredTree T Q e)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (T' : Refinement P) (N : MirroredTree T' Q e) (_E : MirroredExtension M N),
      ∀ i : LeafIndex T', ∀ x ∈ (N.toCover.referenceLeaf i).closed,
        ∀ y ∈ (N.toCover.referenceLeaf i).closed, dist x y < ε := by
  let U : ∀ i : LeafIndex T, PlanarRefinement (M.toCover.referenceLeaf i) :=
    fun i => Classical.choose
      (R148PlanarClosedMesh.exists_closed_mesh (M.toCover.referenceLeaf i) ε hε)
  have hU : ∀ i, PlanarWholeClosedMesh (U i) ε := by
    intro i j x hx y hy
    have hsmall := Classical.choose_spec
      (R148PlanarClosedMesh.exists_closed_mesh (M.toCover.referenceLeaf i) ε hε)
    exact (hsmall (referenceLeaf (U i) j) (referenceLeaf_mem (U i) j)).2 x hx y hy
  obtain ⟨D⟩ := exists_reverse_graft M U
  exact ⟨D.actualTree,D.mirroring,D.extension,D.reference_mesh ε hU⟩

/-- After the preceding actual-directed small-mesh graft, a genuinely
constructed reference-directed step makes BOTH whole closed meshes small
while retaining the complete old map and common-parent containment. -/
theorem exists_both_closed_mesh_step {P : Cell} {T : Refinement P} {Q : PlanarCell}
    {e : ↥(range P.circle) ≃ₜ ↥Q.boundary} (M : MirroredTree T Q e)
    (ε : ℝ) (hε : 0 < ε)
    (hT : ∀ i : LeafIndex T, ∀ x ∈ (sourceLeaf T i).closed,
      ∀ y ∈ (sourceLeaf T i).closed, dist x y < ε) :
    ∃ (T' : Refinement P) (N : MirroredTree T' Q e) (_E : MirroredExtension M N),
      (∀ i : LeafIndex T', ∀ x ∈ (sourceLeaf T' i).closed,
        ∀ y ∈ (sourceLeaf T' i).closed, dist x y < ε) ∧
      (∀ i : LeafIndex T', ∀ x ∈ (N.toCover.referenceLeaf i).closed,
        ∀ y ∈ (N.toCover.referenceLeaf i).closed, dist x y < ε) := by
  obtain ⟨T',N,E,hN⟩ := exists_reverse_closed_mesh_step M ε hε
  refine ⟨T',N,E,?_,hN⟩
  intro i x hx y hy
  exact hT (E.parentIndex i) x (E.actual_parent_closed_subset i hx)
    y (E.actual_parent_closed_subset i hy)

end RauzyN4.R148ReversePlanarRefinement
