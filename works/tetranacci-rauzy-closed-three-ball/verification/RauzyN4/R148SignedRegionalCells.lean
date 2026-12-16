import RauzyN4.R148CoherentRegionalDrawing
import RauzyN4.R148SelectedWordEndpoints
import RauzyN4.PlanarConsistentBoundaryRun
import RauzyN4.BingPolygonWordsUsedVertices

/-! Geometric data of the actual selected signed words in either global
orientation. An interior mate can hit the regional rim only at its own
two registered physical endpoints. -/
noncomputable section
open Set Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.R148SignedRegionalCells
open Coloured PlanarMesh PlanarOriginalFixedReference PlanarOriginalWallLevels
open PlanarOriginalGlobalPatch PlanarOriginalSideGate PlanarOriginalRegionalTrace
open PlanarOriginalBoundaryFlags (wholeEdge)
open PlanarOriginalBoundaryBalance PlanarOriginalEndpointPlacement PlanarConsistentBoundaryRun
open R148RegionalWallDrawing R148PlanarRestartGeometry R148CoherentRegionalDrawing
open R148SelectedWordEndpoints BingPolygonWordsUsedVertices
open R148LiteralFrameRealization BingLiteralPLFrameRealization BingActualInitialPLRealization
open R148ActualSphereCompactification R148SteppedSurfaceProjection BingPhysicalColouredTileTransport
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

def oriented {I F : Type} (w : PolygonWords Z4 F I) : Bool → PolygonWords Z4 F I
  | false => w
  | true => reversed w

def physical (d j : ℕ) (H : E3 → E3) (v : Z4) : E3 :=
  H ((toRaw d j).symm (drawingPoint v))

private theorem name_raw (d j : ℕ) (x : E3) : physicalName 3 (toRaw d j x)=nameAt d j x :=
  congrArg (name 3) (planeEuclideanHomeomorph.symm_apply_apply _)

private theorem name_through_inverse {X Y Z : Type}
    [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (p : X → Z) (q : Y → Z)
    (same : ∀ x, q (e x)=p x) (y : Y) : p (e.symm y)=q y :=
  (same (e.symm y)).symm.trans (congrArg q (e.apply_symm_apply y))

variable {d N : ℕ} {T : MeshPatch E3} {b : TargetCut T} {H : E3 → E3}

/-- The only orientation-sensitive interface used for drawing individual
cells. Its source face and exact geometric edge do not depend on a reversal. -/
structure Facts (F : Type) (idx : Region d (N+36) T H b.c ≃ F)
    (w : PolygonWords Z4 F (patchAt d N T b H).I) : Prop where
  uses : ∀ a, (patchAt d N T b H).rims (idx.symm a.1) (w.edge a)
  point : ∀ a x, nameAt d (N+36) x=(w.edge a).val.val → (Single w a ↔ H x∈T.rim b.c)
  boundary : ∀ a, Single w a ↔ H '' wholeEdge d (N+36) (w.edge a).val ⊆ T.rim b.c
  ends : ∀ a, skel 1 ∩ body (w.edge a).val =
    {drawingPoint (w.start a),drawingPoint (w.start (wordNext w.size a))}
  stepped : ∀ a, latticeVec (w.start a)∈surface

private theorem single_flip {I F : Type} (w : PolygonWords Z4 F I) (a : WordDart w.size) :
    Single (reversed w) a ↔ Single w (flip a) := by
  constructor
  · intro one u same
    have h := one (flip u) ((reversed_edge w u).trans same)
    exact (PlanarConsistentBoundaryRun.flip_flip u).symm.trans
      (congrArg PlanarConsistentBoundaryRun.flip h)
  · intro one
    simpa only [PlanarConsistentBoundaryRun.flip_flip] using reversed_single w (flip a) one

theorem signed_facts (C : Census d (N+36) T H b.c) (r : Bool) :
    Facts (b := b) C.F C.idx (oriented C.w r) := by
  cases r with
  | false => exact ⟨C.uses,C.sample,C.boundary,fun a => (C.endpoints a).1,fun a => (C.endpoints a).2.2⟩
  | true =>
    refine ⟨fun a => C.uses (flip a),fun a x eq => (single_flip C.w a).trans (C.sample (flip a) x eq),
      fun a => (single_flip C.w a).trans (C.boundary (flip a)),?_,
      fun a => (C.endpoints (wordNext _ (flip a))).2.2⟩
    intro a
    change skel 1 ∩ body (C.w.edge (flip a)).val =
      {drawingPoint (C.w.start (wordNext _ (flip a))),
        drawingPoint (C.w.start (wordNext _ (flip (wordNext _ a))))}
    rw [next_flip_next,(C.endpoints (flip a)).1]
    exact Set.pair_comm _ _

variable (D : Layout d N T b H) {F : Type} {idx : Region d (N+36) T H b.c ≃ F}
  {w : PolygonWords Z4 F (patchAt d N T b H).I} (U : Facts (b := b) F idx w)

include U in
theorem raw_tail (a : WordDart w.size) :
    drawingPoint (w.start a)∈skel 1 ∩ body (w.edge a).val :=
  (U.ends a).symm.subset (by simp)

include U in
theorem raw_head (a : WordDart w.size) :
    drawingPoint (w.start (wordNext w.size a))∈body (w.edge a).val :=
  ((U.ends a).symm.subset (by simp : drawingPoint (w.start (wordNext w.size a)) ∈
    {drawingPoint (w.start a),drawingPoint (w.start (wordNext w.size a))})).2

include U in
theorem raw_port (v : UsedVertex w) :
    drawingPoint v.val∈(patchAt d N T b H).ports := by
  obtain ⟨a,ea⟩ := v.property
  let j := N+36
  letI := PlanarOriginalWallRegions.finite_wall_faces g d j
  let rows (z : Region d j T H b.c) := z.val.val
  have inj : Function.Injective rows := Subtype.val_injective.comp Subtype.val_injective
  rw [←ea]
  exact (lower_equalities rows inj).2.symm.subset
    ⟨side_carrier _ (w.edge a) (raw_tail U a).2,(raw_tail U a).1⟩

def place (v : UsedVertex w) : MeshPlane := D.draw (drawingPoint v.val)

include U in
theorem placed (v : UsedVertex w) : D.embed (place D v)=physical d (N+36) H v.val :=
  pointwise_toRaw D (ports_carrier _ (raw_port U v))

include U in
theorem place_square (v : UsedVertex w) : place D v∈square :=
  D.dp.bijOn.mapsTo (ports_carrier _ (raw_port U v))

include U in
theorem place_skeleton (v : UsedVertex w) :
    place D v∈D.draw '' (patchAt d N T b H).graph := by
  obtain ⟨a,ea⟩ := v.property
  exact ⟨drawingPoint v.val,mem_iUnion.mpr ⟨w.edge a,ea ▸ (raw_tail U a).2⟩,rfl⟩

include U in
theorem place_deep (v : UsedVertex w) :
    D.embed (place D v) ∈ H '' (A d).vertices (N+36) :=
  (D.ports.subset (mem_image_of_mem D.embed (mem_image_of_mem D.draw (raw_port U v)))).2

include U in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
/-- Use the exact-name test in the interior of the specific row. This
removes the need to reconstruct a second boundary-edge covering. -/
theorem internal_rim (a : WordDart w.size) (many : ¬Single w a) {y : MeshPlane}
    (side : y∈D.draw '' (patchAt d N T b H).X.side (w.edge a)) (rim : y∈frontier square) :
    y=D.draw (drawingPoint (w.start a)) ∨ y=D.draw (drawingPoint (w.start (wordNext w.size a))) := by
  let j := N+36
  let e := w.edge a
  obtain ⟨x,hx,rfl⟩ := side
  have xe : x∈body e.val := hx
  have xc := side_carrier (patchAt d N T b H) e hx
  have low : x∈skel 1 := by
    by_contra h
    change ¬rank (physicalName 3 x)<1 at h
    have upper := common_rank_le 3 1 e.val xe
    have one : rank (physicalName 3 x)=1 := by omega
    have exactName : physicalName 3 x=e.val.val :=
      sourceGeometry.sameRank 1 e.val (planeEuclideanHomeomorph.symm x) one xe
    let z := (toRaw d j).symm x
    have nz : nameAt d j z=e.val.val :=
      (@name_through_inverse E3 E3 (Set R148LiteralMacroVertexOracle.Address) _ _
        (toRaw d j) (nameAt d j) (physicalName 3) (name_raw d j) x).trans exactName
    have placedEq : D.embed (D.draw x) = H z := pointwise_toRaw D xc
    have hr : H z∈T.rim b.c := by
      rw [←placedEq]
      exact D.rim.subset (mem_image_of_mem D.embed rim)
    exact many ((U.point a z nz).mpr hr)
  rcases (U.ends a).subset ⟨low,xe⟩ with h|h
  · exact Or.inl (congrArg D.draw h)
  · exact Or.inr (congrArg D.draw h)

end RauzyN4.R148SignedRegionalCells
