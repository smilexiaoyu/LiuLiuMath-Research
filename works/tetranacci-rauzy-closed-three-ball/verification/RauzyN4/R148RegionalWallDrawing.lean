import RauzyN4.PlanarOriginalFixedReference

/-! The whole polygonal drawing in an arbitrary restarted target disk.
One PL map carries its raw disks, complete edge graph and every port
to their exact images in that disk under the given reference map. -/
noncomputable section
open Set Topology
open DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.R148RegionalWallDrawing

open R148LiteralFrameRealization R148ActualSphereCompactification
open BingLiteralPLFrameRealization BingActualInitialPLRealization BingPhysicalColouredTileTransport
open R148AdaptiveBlockCoordinates R148SteppedSurfaceProjection
open PlanarMesh PlanarOriginalGlobalPatch PlanarOriginalWallLevels PlanarOriginalWallRegions
open PlanarOriginalFixedReference

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

def forward (j : ℕ) : E3 → E3 := physicalInitial^[j]
def back (j : ℕ) : E3 → E3 := physicalInitial.symm^[j]

theorem back_forward (j : ℕ) : Function.LeftInverse (back j) (forward j) :=
  (show Function.LeftInverse physicalInitial.symm physicalInitial from physicalInitial.left_inv).iterate j

theorem forward_back (j : ℕ) : Function.LeftInverse (forward j) (back j) :=
  (show Function.LeftInverse physicalInitial physicalInitial.symm from physicalInitial.right_inv).iterate j

private theorem chart_power (j : ℕ) (y : stablePlane) :
    planeEuclideanHomeomorph (power g j y) = forward j (planeEuclideanHomeomorph y) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change planeEuclideanHomeomorph (ambientInitial (power g j y)) = _
    rw [ambientInitial_chart,ih]
    exact (Function.iterate_succ_apply' (f := (physicalInitial : E3 → E3)) j _).symm

private theorem map_trans_symm_cancel {X Y Z W : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (e : X ≃ₜ Y) (f : Y ≃ₜ Z) (h : Z → W) (z : Z) :
    h (f (e ((e.trans f).symm z))) = h z := by
  exact congrArg h ((e.trans f).apply_symm_apply z)

theorem placed_coordinate (d j : ℕ) (x : E3) :
    coords g (d+8+j) (position d x) = forward j x := by
  change planeEuclideanHomeomorph (R148ActualStoppedHierarchy.level g (d+8+j) (position d x)) = _
  rw [R148ActualStoppedHierarchy.level_add,chart_power]
  unfold position coords
  exact @map_trans_symm_cancel E3 stablePlane E3 E3 _ _ _
    (R148ActualStoppedHierarchy.level g (d+8)) planeEuclideanHomeomorph (forward j) x

private theorem level_coordinate (d j : ℕ) (x : E3) :
    R148ActualStoppedHierarchy.level g (d+8+j) (position d x) =
      planeEuclideanHomeomorph.symm (forward j x) := by
  apply planeEuclideanHomeomorph.injective
  exact (placed_coordinate d j x).trans (planeEuclideanHomeomorph.apply_symm_apply _).symm

theorem disk_formula (d j : ℕ) (w : WallFace g d j) :
    (A d).closedFace j w = back j '' body w.val := by
  ext x
  change coords g (d+8+j) (position d x) ∈ body w.val ↔ _
  rw [placed_coordinate]
  constructor
  · intro hx
    exact ⟨forward j x,hx,back_forward j x⟩
  · rintro ⟨y,hy,rfl⟩
    rwa [forward_back j y]

theorem graph_formula (d j : ℕ) :
    (A d).skeleton j = (A d).carrier ∩ forward j ⁻¹' skel 2 := by
  ext x
  change (x ∈ (A d).carrier ∧ R148ActualStoppedHierarchy.level g (d+8+j) (position d x) ∈ skeleton 3 2) ↔
    (x ∈ (A d).carrier ∧ planeEuclideanHomeomorph.symm (forward j x) ∈ skeleton 3 2)
  rw [level_coordinate]

theorem vertices_formula (d j : ℕ) :
    (A d).vertices j = (A d).carrier ∩ forward j ⁻¹' skel 1 := by
  ext x
  change (x ∈ (A d).carrier ∧ R148ActualStoppedHierarchy.level g (d+8+j) (position d x) ∈ skeleton 3 1) ↔
    (x ∈ (A d).carrier ∧ planeEuclideanHomeomorph.symm (forward j x) ∈ skeleton 3 1)
  rw [level_coordinate]

private theorem port_in_graph (P : MeshPatch E3) : P.ports ⊆ P.graph := by
  rintro _ ⟨e,b,rfl⟩
  have u : portParam b ∈ Icc (0:ℝ) 1 := by cases b <;> norm_num [portParam]
  exact mem_iUnion.mpr ⟨e,(P.X.arc_pl e).bijOn.mapsTo u⟩

/-- Both lower strata are exact on each finite selection of absolute disks. -/
theorem lower_equalities {C : Type} [Finite C] (F : C → Row 2) (inj : Function.Injective F) :
    (patch F inj).graph = (patch F inj).carrier ∩ skel 2 ∧
    (patch F inj).ports = (patch F inj).carrier ∩ skel 1 := by
  let P := patch F inj
  constructor
  · refine Subset.antisymm (fun _ h => ⟨P.graph_carrier h,patch_graph F inj h⟩) ?_
    rintro x ⟨hx,lower⟩
    obtain ⟨c,xc⟩ := mem_iUnion.mp hx
    obtain ⟨e,xe⟩ := mem_iUnion.mp ((rim_by_whole_edges (F c)).subset ⟨lower,xc⟩)
    exact mem_iUnion.mpr ⟨⟨e.val,c,e.property⟩,xe⟩
  · refine Subset.antisymm (fun _ h => ⟨P.graph_carrier (port_in_graph P h),patch_ports F inj h⟩) ?_
    rintro x ⟨hx,lower⟩
    obtain ⟨c,xc⟩ := mem_iUnion.mp hx
    have l : rank (physicalName 3 x) < 1 := lower
    have two : x ∈ skel 2 := by change rank (physicalName 3 x) < 2; omega
    obtain ⟨e,xe⟩ := mem_iUnion.mp ((rim_by_whole_edges (F c)).subset ⟨two,xc⟩)
    let i : Edge F := ⟨e.val,c,e.property⟩
    rcases (interval_data i.val).choose_spec.2.subset ⟨lower,xe⟩ with h | h
    · exact ⟨i,false,h⟩
    · exact ⟨i,true,h⟩

abbrev Region (d j : ℕ) (T : MeshPatch E3) (H : E3 → E3) (c : T.C) :=
  {w : WallFace g d j // H '' (A d).closedFace j w ⊆ T.X.disk c}

def regionalPatch (d j : ℕ) (T : MeshPatch E3) (H : E3 → E3) (c : T.C) : MeshPatch E3 := by
  letI := finite_wall_faces g d j
  let F (w : Region d j T H c) := w.val.val
  exact patch F (Subtype.val_injective.comp Subtype.val_injective)

private theorem covers (d j : ℕ) :
    (⋃ w : WallFace g d j, (A d).closedFace j w) = (A d).carrier := by
  change (⋃ w : WallFace g d j, position d ⁻¹' whole g (d+8+j) w.val) = position d ⁻¹' walls g d
  calc
    _ = position d ⁻¹' (⋃ w : WallFace g d j, whole g (d+8+j) w.val) :=
      Set.preimage_iUnion.symm
    _ = _ := congrArg (fun S : Set E3 => position d ⁻¹' S) (wall_cover ambientInitial_advances d j)

/-- The fixed-coordinate version needs only PL on the actual reference carrier.
In particular the initial source normalization need not be PL. -/
theorem region_cover (d j N : ℕ) (le : N ≤ j) (T : MeshPatch E3) (H : E3 → E3)
    (pl : IsPLHomeomorphOn H (A d).carrier T.carrier)
    (gr : T.graph ⊆ H '' (A d).skeleton N) (c : T.C) :
    T.X.disk c = ⋃ w : Region d j T H c, H '' (A d).closedFace j w.val := by
  letI := finite_wall_faces g d j
  let U := ⋃ w : Region d j T H c, H '' (A d).closedFace j w.val
  have compact : IsCompact (A d).carrier :=
    (position d).isCompact_preimage.mpr (walls_compact g d)
  have closedFace (w : WallFace g d j) : IsClosed ((A d).closedFace j w) := by
    rw [← (A d).closure_eq j w]
    exact isClosed_closure
  have cl : IsClosed U := isClosed_iUnion_of_finite fun w =>
    ((compact.of_isClosed_subset (closedFace w.val)
      ((A d).faces_in j w.val)).image_of_continuousOn
      (pl.isPiecewiseAffineOn.continuousOn.mono ((A d).faces_in j w.val))).isClosed
  have coveredInterior : T.X.disk c \ T.rim c ⊆ U := by
    intro y hy
    obtain ⟨x,hx,e⟩ := pl.bijOn.surjOn (subset_iUnion T.X.disk c hy.1)
    obtain ⟨w,hw⟩ := mem_iUnion.mp ((covers d j).symm.subset hx)
    obtain ⟨b,hb⟩ := later_face_in_one_region (A d) T le w pl gr
    have yw : y ∈ H '' (A d).closedFace j w := ⟨x,hw,e⟩
    have cb : c=b := by
      by_contra ne
      exact hy.2 (T.X.disk_inter c b ne ⟨hy.1,hb yw⟩)
    exact mem_iUnion.mpr ⟨⟨w,cb.symm ▸ hb⟩,yw⟩
  have den : closure (T.X.disk c \ T.rim c) = T.X.disk c :=
    (T.X.chart_pl c).closure_sdiff_image_stdSimplexBoundary
  exact Subset.antisymm (den.symm.subset.trans (closure_minimal coveredInterior cl)) (iUnion_subset fun w => w.property)

/-- For every restart the same map from raw coordinates gives a finite PL
drawing of the entire region, the exact clipped fine graph, all clipped fine
vertices, and all individually named closed faces. -/
theorem regional_drawing (d j N : ℕ) (le : N ≤ j) (T : MeshPatch E3) (H : E3 → E3)
    (hH : IsPLHomeomorphOn H (A d).carrier T.carrier)
    (gr : T.graph ⊆ H '' (A d).skeleton N) (c : T.C) :
    let P := regionalPatch d j T H c
    let D := H ∘ back j
    IsPLHomeomorphOn D P.carrier (T.X.disk c) ∧
    D '' P.graph = T.X.disk c ∩ H '' (A d).skeleton j ∧
    D '' P.ports = T.X.disk c ∩ H '' (A d).vertices j ∧
    ∀ w : Region d j T H c, D '' body w.val.val = H '' (A d).closedFace j w.val := by
  classical
  letI := finite_wall_faces g d j
  let F (w : Region d j T H c) := w.val.val
  let inj : Function.Injective F := Subtype.val_injective.comp Subtype.val_injective
  let P := patch F inj
  let D := H ∘ back j
  change IsPLHomeomorphOn D P.carrier (T.X.disk c) ∧ _
  have each (w : Region d j T H c) : D '' body (F w) = H '' (A d).closedFace j w.val := by
    calc
      _ = H '' (back j '' body (F w)) := (Set.image_image H (back j) (body (F w))).symm
      _ = _ := congrArg (fun S : Set E3 => H '' S) (disk_formula d j w.val).symm
  have img : D '' P.carrier = T.X.disk c := by
    rw [region_cover d j N le T H hH gr c]
    change D '' (⋃ w, body (F w)) = _
    rw [Set.image_iUnion]
    exact iUnion_congr each
  have inA {x : E3} (hx : x ∈ P.carrier) : back j x ∈ (A d).carrier := by
    obtain ⟨w,hw⟩ := mem_iUnion.mp hx
    exact (A d).faces_in j w.val ((disk_formula d j w.val).symm.subset ⟨x,hw,rfl⟩)
  have sub : back j '' P.carrier ⊆ (A d).carrier := by
    rintro _ ⟨x,hx,rfl⟩
    exact inA hx
  letI := P.fC
  have poly : IsPolyhedron P.carrier :=
    IsPolyhedron.iUnion fun w => (show IsPLBall 2 (P.X.disk w) from ⟨_,P.X.chart_pl w⟩).isPolyhedron
  have pb := (physicalInitial_inverse_iterate_isPL j).restrict poly (subset_univ _)
  have ip : IsPolyhedron (back j '' P.carrier) :=
    poly.image_of_isPiecewiseAffineOn pb.isPiecewiseAffineOn pb.bijOn.injOn
  have pl : IsPLHomeomorphOn D P.carrier (T.X.disk c) := by
    have target : H '' (back j '' P.carrier) = T.X.disk c :=
      (Set.image_image H (back j) P.carrier).trans img
    rw [← target]
    exact pb.trans (hH.restrict ip sub)
  have clipping (B S : Set E3) (form : S = (A d).carrier ∩ forward j ⁻¹' B) :
      D '' (P.carrier ∩ B) = T.X.disk c ∩ H '' S := by
    ext y
    constructor
    · rintro ⟨x,⟨hp,lo⟩,rfl⟩
      refine ⟨img.subset ⟨x,hp,rfl⟩,back j x,?_,rfl⟩
      rw [form]
      exact ⟨inA hp,show forward j (back j x) ∈ B from (forward_back j x).symm ▸ lo⟩
    · rintro ⟨yc,u,us,e⟩
      obtain ⟨x,hx,v⟩ := img.symm.subset yc
      have both := form.subset us
      have xu : back j x = u := hH.bijOn.injOn (inA hx) both.1 (v.trans e.symm)
      have raw : forward j (back j x) ∈ B := xu.symm ▸ both.2
      rw [forward_back j x] at raw
      exact ⟨x,⟨hx,raw⟩,v⟩
  have eqs := lower_equalities F inj
  exact ⟨pl,eqs.1.symm ▸ clipping _ _ (graph_formula d j),
    eqs.2.symm ▸ clipping _ _ (vertices_formula d j),each⟩

end RauzyN4.R148RegionalWallDrawing
