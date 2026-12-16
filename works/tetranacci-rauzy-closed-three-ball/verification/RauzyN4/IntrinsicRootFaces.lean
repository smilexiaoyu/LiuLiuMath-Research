import RauzyN4.ExclusiveDensity
import RauzyN4.PerimeterSeams

/-! Relative topology INSIDE the actual full boundary, not in the ambient
four-space. Every complete root is regular closed there and its full relative
frontier is exactly its previously constructed third-tile seam circle. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4
set_option maxHeartbeats 3000000

abbrev BoundarySpace := frontier (planeTranslate 0)
def boundaryVal (x : BoundarySpace) : R4 := x.val.val

theorem boundaryVal_embedding : Topology.IsEmbedding boundaryVal :=
  Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal

theorem boundaryVal_continuous : Continuous boundaryVal := boundaryVal_embedding.continuous

def boundaryFace (r : Fin 12) : Set BoundarySpace := boundaryVal ⁻¹' rootContact r

theorem boundaryFace_isClosed (r : Fin 12) : IsClosed (boundaryFace r) :=
  (rootContact_isCompact r).isClosed.preimage boundaryVal_continuous

theorem boundaryPoint_in_tile (x : BoundarySpace) : boundaryVal x ∈ originalTile := by
  have hx : x.val ∈ planeTranslate 0 := (planeTranslate_isClosed 0).frontier_subset x.property
  simpa only [planeTranslate,translatedTile_zero,Set.mem_ofPred_eq,boundaryVal] using hx

theorem rootContact_on_boundary (r : Fin 12) {x : R4} (hx : x ∈ rootContact r) :
    (⟨x,originalTile_subset_plane hx.1⟩ : stablePlane) ∈ frontier (planeTranslate 0) := by
  rw [original_frontier_eq_twelve_contacts]
  apply mem_iUnion₂.mpr
  refine ⟨rootAt r,rootAt_mem r,?_,hx.2⟩
  change x ∈ translatedTile 0
  rw [translatedTile_zero]
  exact hx.1

def liftRootPoint (r : Fin 12) (x : R4) (hx : x ∈ rootContact r) : BoundarySpace :=
  ⟨⟨x,originalTile_subset_plane hx.1⟩,rootContact_on_boundary r hx⟩

@[simp] theorem boundaryVal_liftRootPoint (r : Fin 12) (x : R4) (hx : x ∈ rootContact r) :
    boundaryVal (liftRootPoint r x hx)=x := rfl

theorem boundaryFace_cover (x : BoundarySpace) : ∃ r : Fin 12,x ∈ boundaryFace r := by
  have hx : x.val ∈ frontier (planeTranslate 0) := x.property
  rw [original_frontier_eq_twelve_contacts] at hx
  obtain ⟨q,hq,h0,hxq⟩ := mem_iUnion₂.mp hx
  rw [← rootAt_range] at hq
  obtain ⟨r,_,hr⟩ := Finset.mem_image.mp hq
  refine ⟨r,boundaryPoint_in_tile x,?_⟩
  change boundaryVal x ∈ translatedTile (rootAt r)
  rwa [hr]

def boundaryOnly (r : Fin 12) : Set BoundarySpace :=
  (⋃ j : {j : Fin 12 // j ≠ r},boundaryFace j.val)ᶜ

theorem boundaryOnly_isOpen (r : Fin 12) : IsOpen (boundaryOnly r) := by
  have hc : IsClosed (⋃ j : {j : Fin 12 // j ≠ r},boundaryFace j.val) :=
    isClosed_iUnion_of_finite (fun j : {j : Fin 12 // j ≠ r} => boundaryFace_isClosed j.val)
  exact hc.isOpen_compl

theorem boundaryOnly_subset_face (r : Fin 12) : boundaryOnly r ⊆ boundaryFace r := by
  intro x hx
  obtain ⟨j,hj⟩ := boundaryFace_cover x
  by_cases he : j=r
  · rwa [he] at hj
  · exact (hx (mem_iUnion.mpr ⟨⟨j,he⟩,hj⟩)).elim

theorem boundaryOnly_subset_interior (r : Fin 12) : boundaryOnly r ⊆ interior (boundaryFace r) := by
  intro x hx
  exact mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset ((boundaryOnly_isOpen r).mem_nhds hx) (boundaryOnly_subset_face r))

theorem rootExclusive_on_boundary (r : Fin 12) :
    boundaryVal '' (boundaryVal ⁻¹' rootExclusive r)=rootExclusive r := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hy
  · intro hx
    exact ⟨liftRootPoint r x hx.1,hx,rfl⟩

theorem rootExclusive_boundary_closure (r : Fin 12) :
    closure (boundaryVal ⁻¹' rootExclusive r)=boundaryFace r := by
  rw [boundaryVal_embedding.closure_eq_preimage_closure_image,rootExclusive_on_boundary,rootExclusive_dense]
  rfl

theorem rootExclusive_subset_only (r : Fin 12) : boundaryVal ⁻¹' rootExclusive r ⊆ boundaryOnly r := by
  intro x hx hh
  obtain ⟨j,hj⟩ := mem_iUnion.mp hh
  have ha := eighteen_a3_ne_zero (twelveRoots_subset_eighteen (rootAt_mem j.val))
  exact root_noThird_avoids_lattice hx ha.1 ha.2 (rootAt_injective.ne j.property) hj.2

theorem boundaryOnly_closure (r : Fin 12) : closure (boundaryOnly r)=boundaryFace r := by
  apply Set.Subset.antisymm
  · exact (boundaryFace_isClosed r).closure_subset_iff.mpr (boundaryOnly_subset_face r)
  · have h := closure_mono (rootExclusive_subset_only r)
    rwa [rootExclusive_boundary_closure] at h

theorem boundaryFace_regular_closed (r : Fin 12) :
    closure (interior (boundaryFace r))=boundaryFace r := by
  apply Set.Subset.antisymm
  · exact (boundaryFace_isClosed r).closure_subset_iff.mpr interior_subset
  · have h := closure_mono (boundaryOnly_subset_interior r)
    rwa [boundaryOnly_closure] at h

theorem boundaryFaces_avoid_interior {r j : Fin 12} (hj : j ≠ r) :
    Disjoint (boundaryFace j) (interior (boundaryFace r)) := by
  have hs : boundaryOnly j ⊆ (interior (boundaryFace r))ᶜ := by
    intro x hx hi
    exact hx (mem_iUnion.mpr ⟨⟨r,hj.symm⟩,interior_subset hi⟩)
  have hc := isOpen_interior.isClosed_compl.closure_subset_iff.mpr hs
  rw [boundaryOnly_closure] at hc
  exact Set.disjoint_left.mpr (fun _ hx hi => hc hx hi)

theorem boundaryFace_interior_eq_only (r : Fin 12) : interior (boundaryFace r)=boundaryOnly r := by
  apply Set.Subset.antisymm
  · intro x hx hnot
    obtain ⟨j,hj⟩ := mem_iUnion.mp hnot
    exact Set.disjoint_left.mp (boundaryFaces_avoid_interior j.property) hj hx
  · exact boundaryOnly_subset_interior r

theorem boundaryFace_interior_nonempty (r : Fin 12) : (interior (boundaryFace r)).Nonempty := by
  let x := liftRootPoint r (rootExclusivePoint r) (rootExclusivePoint_mem r)
  refine ⟨x,boundaryOnly_subset_interior r ?_⟩
  intro hh
  obtain ⟨j,hj⟩ := mem_iUnion.mp hh
  have ha := eighteen_a3_ne_zero (twelveRoots_subset_eighteen (rootAt_mem j.val))
  exact rootExclusivePoint_no_other r ha.1 ha.2 (rootAt_injective.ne j.property) hj.2

theorem boundaryFace_frontier_iff (r : Fin 12) (x : BoundarySpace) :
    x ∈ frontier (boundaryFace r) ↔ boundaryVal x ∈ rootPerimeter r := by
  rw [frontier,(boundaryFace_isClosed r).closure_eq,boundaryFace_interior_eq_only]
  constructor
  · rintro ⟨hr,hn⟩
    have hj : ∃ j : {j : Fin 12 // j ≠ r},x ∈ boundaryFace j.val := by
      by_contra hnone
      apply hn
      intro hi
      obtain ⟨j,hj⟩ := mem_iUnion.mp hi
      exact hnone ⟨j,hj⟩
    obtain ⟨j,hj⟩ := hj
    rw [← rootSeam_eq_perimeter]
    exact mem_iUnion₂.mpr ⟨j.val,j.property,(rootJoint_pair_mem _ r j.val).mpr ⟨hr.1,hr.2,hj.2⟩⟩
  · intro hx
    rw [← rootSeam_eq_perimeter] at hx
    obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨h0,hr,hjK⟩ := (rootJoint_pair_mem _ r j).mp hx
    exact ⟨⟨h0,hr⟩,fun h => h (mem_iUnion.mpr ⟨⟨j,hj⟩,h0,hjK⟩)⟩

end RauzyN4
