import RauzyN4.PlanarOriginalEndpointPlacement

/-! The exact lower trace for each selected flag, with the next flag taken
in its own signed cyclic word. -/
noncomputable section
open Set
namespace RauzyN4.R148SelectedWordEndpoints
open Coloured PlanarMesh PlanarOriginalGlobalFlags PlanarOriginalFixedReference
open PlanarOriginalWallLevels PlanarOriginalRegionalFaces PlanarOriginalSideGate
open PlanarOriginalGlobalPatch PlanarOriginalBoundaryFlags PlanarOriginalBoundaryBalance
open PlanarOriginalEndpointPlacement R148RegionalWallDrawing R148LiteralFrameRealization
open R148SteppedSurfaceProjection BingLiteralPLFrameRealization BingPhysicalColouredTileTransport
open DifferentialGeometry.Topology.PiecewiseLinear
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

private def castDart {F : Type} {n m : F → ℕ} (h : n=m) (a : WordDart n) : WordDart m :=
  ⟨a.1,Fin.cast (congrFun h a.1) a.2⟩

private theorem cast_next {F : Type} {n m : F → ℕ} (h : n=m) (a : WordDart n) :
    castDart h (wordNext n a)=wordNext m (castDart h a) := by
  subst m
  rfl

private theorem inclusion_next {F : Type} (n : F → ℕ) (J : Set F)
    (a : WordDart (fun f : J => n f.val)) :
    wordInclusion n J (wordNext _ a)=wordNext n (wordInclusion n J a) := by
  cases a
  rfl

/-- Apply the registered endpoint theorem to the same dart after both
the dependent size cast and the inclusion of the selected polygons. -/
theorem selected_endpoints {I : Type} {S : Set PlanarOriginalGlobalFlags.Addr}
    {J : Set (Face S)} (w : PolygonWords Z4 J I) (row : I → Row 1)
    (same : w.size=((words false S).select J).size)
    (starts : ∀ a, w.start a=((words false S).select J).start (castDart same a))
    (rows : ∀ a, (row (w.edge a)).val=((words false S).select J).edge (castDart same a))
    (a : WordDart w.size) :
    skel 1 ∩ body (row (w.edge a)) =
        {drawingPoint (w.start a),drawingPoint (w.start (wordNext w.size a))} ∧
      drawingPoint (w.start a)≠drawingPoint (w.start (wordNext w.size a)) ∧
      latticeVec (w.start a)∈surface := by
  let W := words false S
  let v := castDart same a
  let u := wordInclusion W.size J v
  have tail : w.start a=W.start u := starts a
  have head : w.start (wordNext w.size a)=W.start (wordNext W.size u) := calc
    _ = (W.select J).start (castDart same (wordNext w.size a)) := starts _
    _ = (W.select J).start (wordNext _ v) := congrArg (W.select J).start (cast_next same a)
    _ = W.start (wordNext W.size u) := congrArg W.start (inclusion_next W.size J v)
  obtain ⟨r,er,ends,ne,hs⟩ := edge_endpoints u
  have e : r=row (w.edge a) := Subtype.ext (er.trans (rows a).symm)
  rw [←e,tail,head]
  exact ⟨ends,ne,hs⟩

/-- All geometric facts refer to one word family in the exact regional
edge type. The source face selection is finite by its equivalence to the
regional wall faces. -/
structure Census (d j : ℕ) (T : MeshPatch E3) (H : E3 → E3) (c : T.C) where
  F : Type
  finiteF : Finite F
  idx : Region d j T H c ≃ F
  w : PolygonWords Z4 F (regionalPatch d j T H c).I
  uses : ∀ a, (regionalPatch d j T H c).rims (idx.symm a.1) (w.edge a)
  unique : ∀ f e, (regionalPatch d j T H c).rims (idx.symm f) e ↔
    ∃! k : Fin (w.size f), w.edge ⟨f,k⟩=e
  sample : ∀ a x, nameAt d j x=(w.edge a).val.val → (Single w a ↔ H x∈T.rim c)
  boundary : ∀ a, Single w a ↔ H '' wholeEdge d j (w.edge a).val ⊆ T.rim c
  endpoints : ∀ a, skel 1 ∩ body (w.edge a).val =
      {drawingPoint (w.start a),drawingPoint (w.start (wordNext w.size a))} ∧
    drawingPoint (w.start a)≠drawingPoint (w.start (wordNext w.size a)) ∧
    latticeVec (w.start a)∈surface

theorem actual (d j N : ℕ) (hn : N≤j) (T : MeshPatch E3) (H : E3 → E3)
    (home : IsPLHomeomorphOn H (A d).carrier T.carrier) (hold : ∀ L∈kept d,H '' L=L)
    (gr : T.graph ⊆ H '' (A d).skeleton N) (c : T.C) (o : WallFace g d 0)
    (within : T.X.disk c ⊆ (A d).closedFace 0 o) : Nonempty (Census d j T H c) := by
  classical
  obtain ⟨s,J,idx,w,same,starts,rows,uses,uniq,sample,bound⟩ :=
    literal_boundary d j N hn T H home hold gr c o within
  letI := PlanarOriginalWallRegions.finite_wall_faces g d j
  exact ⟨⟨J,Finite.of_equiv (Region d j T H c) idx,idx,w,uses,uniq,sample,bound,
    selected_endpoints w (fun e => e.val) same starts rows⟩⟩

end RauzyN4.R148SelectedWordEndpoints
