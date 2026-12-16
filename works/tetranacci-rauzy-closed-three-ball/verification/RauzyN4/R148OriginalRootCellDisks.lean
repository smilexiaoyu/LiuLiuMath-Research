import RauzyN4.R148AlternatingMirroredMeshes
import RauzyN4.R148BoundaryJordanTwoSides
import RauzyN4.IntrinsicRootCircles
import RauzyN4.Goals

/-!
Each complete original root face is identified with an actual Cell.closed.
Its genuine complete frontier circle is retained.  The actual integer
two-puncture homology/Mayer--Vietoris component bound proves that the
face's nonempty interior and nonempty exterior each form ONE entire
complement component.  The already constructed actual Cell disk model
then gives Goals.TwelveRootDisks, with no caller geometry certificate.

This source does not use the BoundarySphereGluing candidate, does not
assume a sphere or disk chart, and does not address the ambient tameness,
local one-connectedness, or whole three-ball targets.
-/

noncomputable section
open Set Topology
open DifferentialGeometry.Topology

namespace RauzyN4.R148OriginalRootCellDisks
open R148FiniteJordanProtection R148BoundaryCircleComponentBound
open R148BoundaryJordanTwoSides R148AlternatingMirroredMeshes

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

/-- The supplied standard Circle homeomorphism is converted to the same
complete loopCircle parameter used by actual Cells. -/
def rootFrontierParameterHomeomorph (r : Fin 12) :
    loopCircle ≃ₜ ↥(frontier (boundaryFace r)) :=
  (AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)).trans
    (rootIntrinsicBoundaryCircle r)

def rootFrontierCircle (r : Fin 12) : C(loopCircle,BoundarySpace) where
  toFun t := (rootFrontierParameterHomeomorph r t : BoundarySpace)
  continuous_toFun := continuous_subtype_val.comp
    (rootFrontierParameterHomeomorph r).continuous

theorem rootFrontierCircle_embedded (r : Fin 12) :
    IsClosedEmbedding (rootFrontierCircle r) := by
  have hi : Function.Injective (rootFrontierCircle r) := by
    intro s t he
    exact (rootFrontierParameterHomeomorph r).injective (Subtype.ext he)
  exact IsClosedEmbedding.of_continuous_injective_isClosedMap
    (rootFrontierCircle r).continuous hi (rootFrontierCircle r).continuous.isClosedMap

/-- Every frontier point occurs, not merely the root's marked seam points. -/
theorem range_rootFrontierCircle (r : Fin 12) :
    range (rootFrontierCircle r) = frontier (boundaryFace r) := by
  apply Subset.antisymm
  · rintro x ⟨t,rfl⟩
    exact (rootFrontierParameterHomeomorph r t).property
  · intro x hx
    obtain ⟨t,ht⟩ := (rootFrontierParameterHomeomorph r).surjective ⟨x,hx⟩
    exact ⟨t,congrArg Subtype.val ht⟩

/-- A point of a different root's actual nonempty interior lies outside
the whole root face, so its exterior is genuinely nonempty. -/
theorem boundaryFace_compl_nonempty (r : Fin 12) : ((boundaryFace r)ᶜ).Nonempty := by
  obtain ⟨s,hs⟩ := exists_ne r
  obtain ⟨q,hq⟩ := boundaryFace_interior_nonempty s
  have hd : Disjoint (boundaryFace r) (interior (boundaryFace s)) :=
    boundaryFaces_avoid_interior hs.symm
  exact ⟨q,fun hr => disjoint_left.mp hd hr hq⟩

/-- The entire original root face is a genuine original Cell closure.
The interior, exterior, and WHOLE original relative frontier are also
identified.  The caller supplies only its original finite root index. -/
theorem actual_root_cell_exists (r : Fin 12) :
    ∃ D : Cell,
      D.inside = interior (boundaryFace r) ∧
      D.outside = (boundaryFace r)ᶜ ∧
      range D.circle = frontier (boundaryFace r) ∧
      D.closed = boundaryFace r := by
  let j := rootFrontierCircle r
  have hj : IsClosedEmbedding j := rootFrontierCircle_embedded r
  let I := interior (boundaryFace r)
  let O := (boundaryFace r)ᶜ
  have hI : IsOpen I := isOpen_interior
  have hO : IsOpen O := (boundaryFace_isClosed r).isOpen_compl
  have hd : Disjoint I O :=
    disjoint_left.mpr (fun _ hx hn => hn (interior_subset hx))
  have hcov : I ∪ O = (range j)ᶜ := by
    change interior (boundaryFace r) ∪ (boundaryFace r)ᶜ =
      (range (rootFrontierCircle r))ᶜ
    rw [range_rootFrontierCircle,compl_frontier_eq_union_interior,
      (boundaryFace_isClosed r).isOpen_compl.interior_eq]
  obtain ⟨p,hp⟩ := boundaryFace_interior_nonempty r
  obtain ⟨q,hq⟩ := boundaryFace_compl_nonempty r
  have hpC : p ∉ range j := hcov.subset (Or.inl hp)
  have hqC : q ∉ range j := hcov.subset (Or.inr hq)
  have hV : connectedComponentIn (range j)ᶜ p ⊆ I :=
    isPreconnected_connectedComponentIn.subset_left_of_subset_union hI hO hd
      ((connectedComponentIn_subset _ _).trans hcov.symm.subset)
      ⟨p,mem_connectedComponentIn hpC,hp⟩
  have hW : connectedComponentIn (range j)ᶜ q ⊆ O :=
    isPreconnected_connectedComponentIn.subset_right_of_subset_union hI hO hd
      ((connectedComponentIn_subset _ _).trans hcov.symm.subset)
      ⟨q,mem_connectedComponentIn hqC,hq⟩
  have hqp : q ∉ connectedComponentIn (range j)ᶜ p :=
    fun h => disjoint_left.mp hd (hV h) hq
  -- This is the already proved integer homology component bound, not a
  -- region-count hypothesis or a planar/spherical recognition argument.
  have hexhaust := circle_complement_eq_two_components j hj p q hpC hqC hqp
  have hVI : connectedComponentIn (range j)ᶜ p = I := by
    apply Subset.antisymm hV
    intro x hx
    rcases hexhaust.subset (hcov.subset (Or.inl hx)) with hxV | hxW
    · exact hxV
    · exact (disjoint_left.mp hd hx (hW hxW)).elim
  have hWO : connectedComponentIn (range j)ᶜ q = O := by
    apply Subset.antisymm hW
    intro x hx
    rcases hexhaust.subset (hcov.subset (Or.inr hx)) with hxV | hxW
    · exact (disjoint_left.mp hd (hV hxV) hx).elim
    · exact hxW
  have hs := two_sides j hj p q hpC hqC hqp
  change IsOpen (connectedComponentIn (range j)ᶜ p) ∧ _ at hs
  rw [hVI,hWO] at hs
  obtain ⟨_,_,_,_,hIc,hOc,hdis,hcover,hFI,hFO,hclI,hclO,_,_⟩ := hs
  let D : Cell := {
    circle := j
    embedded := hj
    inside := I
    outside := O
    inside_open := hI
    outside_open := hO
    inside_pathConnected := hIc
    outside_pathConnected := hOc
    sides_disjoint := hdis
    sides_cover := hcover
    inside_frontier := hFI
    outside_frontier := hFO
    inside_closure := hclI
    outside_closure := hclO }
  refine ⟨D,rfl,rfl,range_rootFrontierCircle r,?_⟩
  exact boundaryFace_regular_closed r

/-- The target is the WHOLE original root contact, not only its boundary
circle or its relative-interior subset. -/
theorem original_root_contact_disk (r : Fin 12) :
    Nonempty (↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ≃ₜ
      ↥(rootContact r)) := by
  obtain ⟨D,_,_,_,hD⟩ := actual_root_cell_exists r
  let F : ↥D.closed ≃ₜ ↥(boundaryFace r) := Homeomorph.setCongr hD
  exact ⟨(cellClosedDiskHomeomorph D).symm.trans
    (F.trans (rootBoundaryFaceHomeomorph r).symm)⟩

/-- A genuine homeomorphism onto each complete specified original root. -/
def rootClosedDiskHomeomorph (r : Fin 12) :
    ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ≃ₜ ↥(rootContact r) :=
  Classical.choice (original_root_contact_disk r)

/-- All twelve specified original roots are closed two-disks.  Both the
actual Cell and its disk map are constructed internally for every root. -/
theorem twelve_root_disks : RauzyN4.Goals.TwelveRootDisks := by
  intro q hq
  rw [← rootAt_range] at hq
  obtain ⟨r,_,hr⟩ := Finset.mem_image.mp hq
  rw [← hr]
  exact ⟨rootClosedDiskHomeomorph r⟩

end RauzyN4.R148OriginalRootCellDisks
