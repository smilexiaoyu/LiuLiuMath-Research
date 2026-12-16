import RauzyN4.R148RegionalWallDrawing
import RauzyN4.PlanarOriginalEdgeCofaces
import RauzyN4.PlanarTargetRectangle

/-! Tests for losing an actual coface on the boundary of a current region.
All fine tiles are read under the same previously chosen H. -/
noncomputable section
open Set Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.PlanarOriginalRegionalRim
open Coloured PlanarMesh PlanarOriginalFixedReference PlanarOriginalWallLevels PlanarOriginalWallRegions
open R148RegionalWallDrawing (Region region_cover)
open R148LiteralFrameRealization R148ActualSphereCompactification BingLiteralPLFrameRealization
open R148AmbientMacroCover R148SteppedSurfaceProjection BingPhysicalColouredTileTransport
open BingActualInitialPLRealization
set_option autoImplicit false

theorem actual_words (d j : ℕ) (P : MeshPatch E3) (H : E3 → E3)
    (home : IsPLHomeomorphOn H (A d).carrier P.carrier)
    (hold : ∀ B ∈ kept d, H '' B=B) (c : P.C) (old : WallFace g d 0)
    (inOld : P.X.disk c ⊆ (A d).closedFace 0 old) :
    ∃ s∈old.val.val, ∃ (J : Set (PlanarOriginalGlobalFlags.Face (PlanarOriginalRegionalFaces.inside s j)))
        (idx : Region d j P H c ≃ J),
      (∀ f, {((idx f).val).val.1,((idx f).val).val.2}=f.val.val.val) ∧
      Nonempty (PolygonWords Z4 J (Set Addr)) := by
  obtain ⟨x,hx⟩ := old.val.property.1
  have xc : x∈⋃ s, body 3 s := by rw [iUnion_body]; trivial
  obtain ⟨s,hs⟩ := mem_iUnion.mp xc
  have os : s∈old.val.val := hx ▸ (show s∈name 3 x from hs)
  refine ⟨s,os,?_⟩
  exact PlanarOriginalRegionalFaces.regional_words ambientInitial_advances (d+8) j old.val s os
    (fun f : Region d j P H c => f.val.val) (Subtype.val_injective.comp Subtype.val_injective)
    (fun f => region_in_initial_whole d j old f.val H home.bijOn.injOn hold inOld f.property)

private theorem firstPL (d : ℕ) :
    IsPLHomeomorphOn (id : E3 → E3) (A d).carrier (T d).carrier := by
  rw [← first_carrier]
  letI := (T d).fC
  have poly : IsPolyhedron (T d).carrier := IsPolyhedron.iUnion fun c =>
    (show IsPLBall 2 ((T d).X.disk c) from ⟨_,(T d).X.chart_pl c⟩).isPolyhedron
  exact poly.isPLHomeomorphOn_id

abbrev OldFine (d j : ℕ) (old : WallFace g d 0) :=
  {w : WallFace g d j // (A d).closedFace j w ⊆ (A d).closedFace 0 old}

theorem old_cover (d j : ℕ) (old : WallFace g d 0) :
    (A d).closedFace 0 old = ⋃ w : OldFine d j old, (A d).closedFace j w.val := by
  have graph : (T d).graph ⊆ id '' (A d).skeleton 0 := by simpa using (first_graph_ports d).1
  have h := region_cover d j 0 (Nat.zero_le j) (T d) id (firstPL d) graph old
  apply Set.Subset.antisymm
  · intro x hx
    have inDisk : x ∈ (T d).X.disk old := (first_disk d old).symm.subset hx
    obtain ⟨w,y,hy,rfl⟩ := mem_iUnion.mp (h.subset inDisk)
    have inside : (A d).closedFace j w.val ⊆ (A d).closedFace 0 old := by
      intro z hz
      exact (first_disk d old).subset (w.property ⟨z,hz,rfl⟩)
    exact mem_iUnion.mpr ⟨⟨w.val,inside⟩,hy⟩
  · intro x hx
    obtain ⟨w,hw⟩ := mem_iUnion.mp hx
    exact w.property hw

private theorem complete_fine_closed (d j : ℕ) (H : E3 → E3) (P : MeshPatch E3)
    (home : IsPLHomeomorphOn H (A d).carrier P.carrier) (f : WallFace g d j) :
    IsClosed (H '' (A d).closedFace j f) := by
  have ck : IsCompact (A d).carrier := (position d).isCompact_preimage.mpr (walls_compact g d)
  have cf : IsClosed ((A d).closedFace j f) :=
    ((A d).closure_eq j f) ▸ (isClosed_closure : IsClosed (closure ((A d).openFace j f)))
  exact ((ck.of_isClosed_subset cf ((A d).faces_in j f)).image_of_continuousOn
    (home.isPiecewiseAffineOn.continuousOn.mono ((A d).faces_in j f))).isClosed

/-- A point approached from the other side of this target region has an
excluded entire fine face in this very same old face. The proof uses closed
finite cofaces and applies to an arbitrary previous H. -/
theorem missing_on_border (d j : ℕ) (P : MeshPatch E3) (H : E3 → E3)
    (home : IsPLHomeomorphOn H (A d).carrier P.carrier)
    (hold : ∀ B ∈ kept d, H '' B=B) (old : WallFace g d 0) (c : P.C) {x : E3}
    (xold : x∈(A d).closedFace 0 old)
    (outer : H x∈closure ((A d).closedFace 0 old \ P.X.disk c)) :
    ∃ f : OldFine d j old, x∈(A d).closedFace j f.val ∧ ¬H '' (A d).closedFace j f.val ⊆ P.X.disk c := by
  classical
  letI := finite_wall_faces g d j
  let J := {f : OldFine d j old // ¬H '' (A d).closedFace j f.val ⊆ P.X.disk c}
  let W := ⋃ f : J, H '' (A d).closedFace j f.val.val
  have closed : IsClosed W := isClosed_iUnion_of_finite fun f : J => complete_fine_closed d j H P home f.val.val
  have covered : (A d).closedFace 0 old \ P.X.disk c ⊆ W := by
    rintro y ⟨yo,yn⟩
    obtain ⟨z,hz,ez⟩ := (hold _ (first_face_kept d old)).symm.subset yo
    obtain ⟨f,hf⟩ := mem_iUnion.mp ((old_cover d j old).subset hz)
    have fy : y∈H '' (A d).closedFace j f.val := ⟨z,hf,ez⟩
    exact mem_iUnion.mpr ⟨⟨f,fun incl => yn (incl fy)⟩,fy⟩
  obtain ⟨f,z,hz,ez⟩ := mem_iUnion.mp (closure_minimal covered closed outer)
  have same := home.bijOn.injOn ((A d).faces_in j f.val.val hz) ((A d).faces_in 0 old xold) ez
  exact ⟨f.val,same ▸ hz,f.property⟩

/-- All cofaces at an interior point of the target region are retained. -/
theorem all_on_interior (d j N : ℕ) (hn : N ≤ j) (P : MeshPatch E3) (H : E3 → E3)
    (home : IsPLHomeomorphOn H (A d).carrier P.carrier) (graph : P.graph ⊆ H '' (A d).skeleton N)
    (c : P.C) {x : E3} (interiorPoint : H x ∈ P.X.disk c \ P.rim c)
    (f : WallFace g d j) (hit : x ∈ (A d).closedFace j f) :
    H '' (A d).closedFace j f ⊆ P.X.disk c := by
  obtain ⟨p,belongs⟩ := later_face_in_one_region (A d) P hn f home graph
  have same : c=p := by
    by_contra ne
    exact interiorPoint.2 (P.X.disk_inter c p ne ⟨interiorPoint.1,belongs (mem_image_of_mem H hit)⟩)
  exact same.symm ▸ belongs

/-- Along a genuine charted rectangle edge inside the old square the
'exterior approach' is a consequence of the two charts and the target rim. -/
theorem outside_approaches {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S D : Set (ℝ × ℝ)} {O B : Set E} (q : (ℝ × ℝ) → E)
    (hq : IsPLHomeomorphOn q S O) (sub : D ⊆ S) (box : q '' D=B)
    {u : ℝ × ℝ} (within : u∈interior S) (onRim : u∈frontier D) :
    q u ∈ closure (O \ B) := by
  have out : u∈closure Dᶜ := by
    rw [frontier_eq_closure_inter_closure] at onRim
    exact onRim.2
  have approach : u∈closure (S \ D) := by
    apply mem_closure_iff.mpr
    intro U op hu
    obtain ⟨z,hus,hz⟩ := mem_closure_iff.mp out (U∩interior S) (op.inter isOpen_interior) ⟨hu,within⟩
    exact ⟨z,hus.1,interior_subset hus.2,hz⟩
  apply ((hq.isPiecewiseAffineOn.continuousOn u (interior_subset within)).mono
    (sdiff_subset : S \ D ⊆ S)).mem_closure approach
  rintro x ⟨xs,xd⟩
  refine ⟨hq.bijOn.mapsTo xs,?_⟩
  rintro xb
  obtain ⟨v,hv,ev⟩ := box.symm.subset xb
  exact xd ((hq.bijOn.injOn (sub hv) xs ev) ▸ hv)

end RauzyN4.PlanarOriginalRegionalRim
