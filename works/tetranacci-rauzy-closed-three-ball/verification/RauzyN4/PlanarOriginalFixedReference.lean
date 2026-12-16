import RauzyN4.PlanarOriginalGlobalPatch
import RauzyN4.R148ActualFiniteSurfaceNames
import RauzyN4.PlanarOriginalGridPorts

/-! The common physical drawing in coordinates of the fixed actual
initial map and the complete compulsory label family at its initial stage. -/
noncomputable section
open Set Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.PlanarOriginalFixedReference

open PlanarMesh PlanarOriginalWallLevels PlanarOriginalWallRegions
open R148LiteralFrameRealization BingLiteralPLFrameRealization BingActualInitialPLRealization
open R148ActualFiniteSurfaceNames R148ActualMarkedStopping R148ActualStoppedHierarchy
open R148LiteralPhysicalStageTerminal R148ActualSphereCompactification
open BingPhysicalColouredTileTransport R148GlobalFacetParents

set_option autoImplicit false
set_option maxHeartbeats 5000000

abbrev g := ambientInitial
def position (d : ℕ) : E3 ≃ₜ E3 := (coords g (d+8)).symm

def A (d : ℕ) : SurfaceLevels E3 := by
  let W := levels g ambientInitial_advances d
  let b := position d
  exact {
    carrier := b ⁻¹' W.carrier, skeleton := fun n => b ⁻¹' W.skeleton n,
    vertices := fun n => b ⁻¹' W.vertices n, face := W.face,
    closedFace := fun n f => b ⁻¹' W.closedFace n f, openFace := fun n f => b ⁻¹' W.openFace n f,
    skel_mono := fun _ _ h => preimage_mono (W.skel_mono h),
    vert_mono := fun _ _ h => preimage_mono (W.vert_mono h),
    skel_in := fun n => preimage_mono (W.skel_in n),
    closure_eq := fun n f => by rw [← b.preimage_closure,W.closure_eq],
    connected := fun n f => b.isConnected_preimage.mpr (W.connected n f),
    faces_in := fun n f => preimage_mono (W.faces_in n f),
    open_off := fun n f => disjoint_left.mpr (fun _ h k => disjoint_left.mp (W.open_off n f) h k) }

def T (d : ℕ) : MeshPatch E3 := by
  letI := finite_wall_faces g d 0
  exact PlanarOriginalGlobalPatch.patch (fun w : WallFace g d 0 => w.val) Subtype.val_injective

/-- The additional closed face labels retain one original side of every
regional disk for orienting the descendant face words. -/
def kept (d : ℕ) : Set (Set E3) :=
  (↑(requiredLabels g d (A d).carrier (position d)) : Set (Set E3)) ∪
    Set.range ((A d).closedFace 0)

theorem required_subset_kept (d : ℕ) :
    (↑(requiredLabels g d (A d).carrier (position d)) : Set (Set E3)) ⊆ kept d :=
  fun _ h => Or.inl h

theorem first_face_kept (d : ℕ) (f : WallFace g d 0) :
    (A d).closedFace 0 f ∈ kept d :=
  Or.inr ⟨f,rfl⟩

theorem kept_finite (d : ℕ) : (kept d).Finite := by
  letI := finite_wall_faces g d 0
  exact (requiredLabels g d (A d).carrier (position d)).finite_toSet.union
    (Set.finite_range (fun f : WallFace g d 0 => (A d).closedFace 0 f))

theorem original_carrier (d : ℕ) :
    position d '' (A d).carrier = stoppedSurface g d := by
  change position d '' (position d ⁻¹' walls g d) = _
  rw [Set.image_preimage_eq _ (position d).surjective]
  unfold walls stoppedSurface stopCell
  simp only [Nat.zero_add]

private theorem trans_symm_cancel {X Y Z : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (e : X ≃ₜ Y) (f : Y ≃ₜ Z) (z : Z) :
    e ((e.trans f).symm z) = f.symm z := by
  exact e.apply_symm_apply (f.symm z)

private theorem symm_preimage_preimage {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (S : Set Y) :
    e.symm ⁻¹' (e ⁻¹' S) = S := by
  ext y
  change e (e.symm y) ∈ S ↔ y ∈ S
  rw [e.apply_symm_apply y]

private theorem unplace (d : ℕ) (x : E3) :
    R148ActualStoppedHierarchy.level g (d+8) (position d x) = planeEuclideanHomeomorph.symm x := by
  unfold position coords
  exact @trans_symm_cancel E3 stablePlane E3 _ _ _
    (R148ActualStoppedHierarchy.level g (d+8)) planeEuclideanHomeomorph x

theorem first_region (d : ℕ) (f : WallFace g d 0) :
    (A d).closedFace 0 f = physicalCommon 3 f.val.val := by
  change position d ⁻¹' (coords g (d+8) ⁻¹' physicalCommon 3 f.val.val) = _
  unfold position
  exact symm_preimage_preimage (coords g (d+8)) (physicalCommon 3 f.val.val)

theorem first_carrier (d : ℕ) : (T d).carrier = (A d).carrier := by
  change (⋃ f : WallFace g d 0, physicalCommon 3 f.val.val) = position d ⁻¹' walls g d
  ext x
  constructor
  · intro hx
    obtain ⟨f,hf⟩ := Set.mem_iUnion.mp hx
    have hface : x ∈ (A d).closedFace 0 f := (first_region d f).symm.subset hf
    exact (A d).faces_in 0 f hface
  · intro hx
    have hw : position d x ∈ walls g d := hx
    have hcover := (wall_cover (g := g) ambientInitial_advances d 0).symm.subset hw
    obtain ⟨f,hf⟩ := Set.mem_iUnion.mp hcover
    refine Set.mem_iUnion.mpr ⟨f,?_⟩
    apply (first_region d f).subset
    exact hf

theorem first_graph_ports (d : ℕ) :
    (T d).graph ⊆ (A d).skeleton 0 ∧ (T d).ports ⊆ (A d).vertices 0 := by
  letI := finite_wall_faces g d 0
  let F (f : WallFace g d 0) := f.val
  have graph := PlanarOriginalGlobalPatch.patch_graph F Subtype.val_injective
  have ports := PlanarOriginalGlobalPatch.patch_ports F Subtype.val_injective
  have inside := (T d).graph_carrier.trans (first_carrier d).subset
  have pg : (T d).ports ⊆ (T d).graph := by
    rintro _ ⟨i,b,rfl⟩
    have t : portParam b ∈ Icc (0:ℝ) 1 := by cases b <;> norm_num [portParam]
    exact mem_iUnion.mpr ⟨i,((T d).X.arc_pl i).bijOn.mapsTo t⟩
  constructor
  · intro x hx
    refine ⟨inside hx,?_⟩
    change R148ActualStoppedHierarchy.level g (d+8) (position d x) ∈ skeleton 3 2
    rw [unplace]
    exact graph hx
  · intro x hx
    refine ⟨inside (pg hx),?_⟩
    change R148ActualStoppedHierarchy.level g (d+8) (position d x) ∈ skeleton 3 1
    rw [unplace]
    exact ports hx

/-- On the old carrier every monotone membership test of the form
“some tile in the complete name has property P” is a union of the
actual disk, edge and endpoint cells, including isolated contacts. -/
theorem from_name (d : ℕ) (P : PlanarOriginalWallLevels.Addr → Prop) :
    FromCells (T d) ((A d).carrier ∩ {x | ∃ t ∈ physicalName 3 x, P t}) := by
  classical
  let C := WallFace g d 0
  let F (f : C) := f.val
  let I := PlanarOriginalGlobalPatch.Edge F
  let cs : Set C := {f | ∃ t ∈ (F f).val, P t}
  let es : Set I := {e | ∃ t ∈ e.val.val, P t}
  let vs := (T d).ports ∩ {x | ∃ t ∈ physicalName 3 x, P t}
  refine ⟨cs,es,vs,inter_subset_left,?_⟩
  ext x
  constructor
  · rintro ⟨hx,t,ht,yes⟩
    obtain ⟨c,xc⟩ := mem_iUnion.mp ((first_carrier d).symm.subset hx)
    have here : (F c).val ⊆ physicalName 3 x := xc
    have le := common_rank_le 3 2 (F c) here
    by_cases dim : rank (physicalName 3 x) = 2
    · have eq := sourceGeometry.sameRank 2 (F c) (planeEuclideanHomeomorph.symm x) dim here
      exact Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨c,t,eq ▸ ht,yes⟩,xc⟩))
    have low : x ∈ physicalSkeleton 3 2 := by change rank (physicalName 3 x)<2; omega
    obtain ⟨e,xe⟩ := mem_iUnion.mp ((PlanarOriginalGlobalPatch.rim_by_whole_edges (F c)).subset ⟨low,here⟩)
    let i : I := ⟨e.val,⟨c,e.property⟩⟩
    have ein : i.val.val ⊆ physicalName 3 x := xe
    have le1 := common_rank_le 3 1 i.val ein
    by_cases one : rank (physicalName 3 x) = 1
    · have eq := sourceGeometry.sameRank 1 i.val (planeEuclideanHomeomorph.symm x) one ein
      exact Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨i,t,eq ▸ ht,yes⟩,xe⟩))
    have low0 : x ∈ physicalSkeleton 3 1 := by change rank (physicalName 3 x)<1; omega
    let a := (PlanarOriginalGlobalPatch.interval_data i.val).choose
    have hit : x ∈ ({a 0,a 1} : Set E3) :=
      (PlanarOriginalGlobalPatch.interval_data i.val).choose_spec.2.subset ⟨low0,ein⟩
    refine Or.inr ⟨?_,t,ht,yes⟩
    rcases hit with z | z
    · exact ⟨i,false,z⟩
    · exact ⟨i,true,z⟩
  · rintro ((hx | hx) | hx)
    · obtain ⟨c,xc⟩ := mem_iUnion.mp hx
      obtain ⟨t,ht,hp⟩ := c.property
      exact ⟨(first_carrier d).subset (mem_iUnion.mpr ⟨c.val,xc⟩),t,xc ht,hp⟩
    · obtain ⟨e,xe⟩ := mem_iUnion.mp hx
      obtain ⟨t,ht,hp⟩ := e.property
      exact ⟨(first_carrier d).subset ((T d).graph_carrier (mem_iUnion.mpr ⟨e.val,xe⟩)),t,xe ht,hp⟩
    · obtain ⟨i,b,eq⟩ := hx.1
      have par : portParam b ∈ Icc (0:ℝ) 1 := by cases b <;> norm_num [portParam]
      exact ⟨(first_carrier d).subset ((T d).graph_carrier (mem_iUnion.mpr
        ⟨i,eq.symm ▸ ((T d).X.arc_pl i).bijOn.mapsTo par⟩)),hx.2⟩

theorem footprint_at (d k r : ℕ) (cal : k+r=d+8) (s : PlanarOriginalWallLevels.Addr) :
    footprint (A d).carrier (position d) (cellAt g k s) =
      (A d).carrier ∩ {x | ∃ t ∈ physicalName 3 x, ancestor t r = s} := by
  ext x
  apply and_congr_right
  intro _
  change s ∈ name 3 (R148ActualStoppedHierarchy.level g k (position d x)) ↔ _
  rw [name_ancestor_image ambientInitial_advances k r (position d x),cal,unplace]
  rfl

private theorem initial_required (d : ℕ) :
    ∀ B ∈ requiredLabels g d (A d).carrier (position d), FromCells (T d) B := by
  classical
  intro B hB
  rcases Finset.mem_union.mp hB with a | b
  · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp a
    have stop := (R148ActualMarkedStopping.mem_cut_iff colourThree.val d v.1 v.2).mp hv
    change FromCells (T d) (footprint (A d).carrier (position d) (cellAt g (0+(d+v.1)) v.2))
    rw [footprint_at d (0+(d+v.1)) (8-v.1) (by have := stop.2.1; omega)]
    exact from_name d _
  · obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp b
    rw [footprint_at d d 8 rfl]
    exact from_name d _

theorem first_disk (d : ℕ) (f : WallFace g d 0) :
    (T d).X.disk f = (A d).closedFace 0 f := (first_region d f).symm

private theorem from_single_disk (P : MeshPatch E3) (c : P.C) : FromCells P (P.X.disk c) := by
  classical
  refine ⟨{c},∅,∅,empty_subset _,?_⟩
  ext x
  simp

theorem initial_labels (d : ℕ) : ∀ B ∈ kept d, FromCells (T d) B := by
  intro B h
  rcases h with required | ⟨f,rfl⟩
  · exact initial_required d B required
  · rw [← first_disk d f]
    exact from_single_disk (T d) f

/-- Pulling a complete regional fine face back under a prior map retains its
side of the very same initial face. The map is only injective on the wall. -/
theorem region_in_initial (d j : ℕ) (old : WallFace g d 0) (w : WallFace g d j)
    (H : E3 → E3) (inj : InjOn H (A d).carrier)
    (hold : ∀ B ∈ kept d, H '' B = B) {region : Set E3}
    (inside : region ⊆ (A d).closedFace 0 old)
    (belongs : H '' (A d).closedFace j w ⊆ region) :
    (A d).closedFace j w ⊆ (A d).closedFace 0 old := by
  intro x hx
  have placed := inside (belongs (mem_image_of_mem H hx))
  obtain ⟨z,hz,eq⟩ := (hold _ (first_face_kept d old)).symm.subset placed
  exact (inj ((A d).faces_in 0 old hz) ((A d).faces_in j w hx) eq) ▸ hz

/-- The preceding inclusion in canonical physical coordinates. This is the
literal whole-row premise of PlanarOriginalRegionalFaces.regional_words. -/
theorem region_in_initial_whole (d j : ℕ) (old : WallFace g d 0) (w : WallFace g d j)
    (H : E3 → E3) (inj : InjOn H (A d).carrier)
    (hold : ∀ B ∈ kept d, H '' B = B) {region : Set E3}
    (inside : region ⊆ (A d).closedFace 0 old)
    (belongs : H '' (A d).closedFace j w ⊆ region) :
    whole g (d+8+j) w.val ⊆ whole g (d+8) old.val := by
  intro y hy
  obtain ⟨x, rfl⟩ := (position d).surjective y
  exact @region_in_initial d j old w H inj hold region inside belongs x hy

theorem fixed_genuine_faces (d N : ℕ) :
    ∃ M ≥ d+8, ∀ (v : Stop d) (n : ℕ), M ≤ d+v.val.1+n → ∀ (a b : PlanarOriginalWallLevels.Addr) (f : R148WholeMacroFaces.FaceId),
      a ∈ R148LiteralMacroVertexOracle.tiles v.val.2 n → b ∉ R148LiteralMacroVertexOracle.tiles v.val.2 n →
      a.2 = (R148WholeMacroFaces.faceState f).1 → b.2 = (R148WholeMacroFaces.faceState f).2.2 →
      a.1+Coloured.Kernel.carryVector (R148WholeMacroFaces.faceState f).2.1=b.1 →
      (cellAt g (d+v.val.1+n) a ∩ cellAt g (d+v.val.1+n) b).Nonempty →
      ∃ j ≥ N, ∃ w : (A d).face j, position d '' (A d).closedFace j w =
        cellAt g (d+v.val.1+n) a ∩ cellAt g (d+v.val.1+n) b := by
  obtain ⟨M,hm,h⟩ := actual_genuine_wall_faces ambientInitial_advances d N
  refine ⟨M,hm,?_⟩
  intro v n hn a b f ha hb af bf eqn hit
  obtain ⟨j,hj,w,eq⟩ := h v n hn a b f ha hb af bf eqn hit
  exact ⟨j,hj,w,(Set.image_preimage_eq _ (position d).surjective).trans eq⟩

end RauzyN4.PlanarOriginalFixedReference
