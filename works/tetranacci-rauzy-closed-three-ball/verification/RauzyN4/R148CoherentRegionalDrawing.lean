import RauzyN4.R148RegionalFourPathSupport
import RauzyN4.PlanarOriginalOrderedGateSides

/-! One regional embedding places every raw point, named face, ordered edge,
gate and support set in the same chart. -/
noncomputable section
open Set Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.R148CoherentRegionalDrawing
open PlanarMesh PlanarOriginalGlobalPatch PlanarOriginalWallLevels PlanarOriginalWallRegions
open PlanarOriginalRegionalTrace PlanarOriginalSideGate PlanarOriginalFixedReference
open PlanarOriginalRegionalSupport PlanarSharedEdgeSectors PlanarOriginalOrderedGateSides
open R148LiteralFrameRealization BingLiteralPLFrameRealization BingPhysicalColouredTileTransport
open R148RegionalWallDrawing R148PlanarRestartGeometry R148PlanarRestartSupport
open R148RegionalFourPathSupport
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

abbrev patchAt (d N : ℕ) (T : MeshPatch E3) (b : TargetCut T) (H : E3 → E3) :=
  regionalPatch d (N+36) T H b.c

theorem side_carrier (P : MeshPatch E3) (i : P.I) : P.X.side i ⊆ P.carrier :=
  (subset_iUnion P.X.side i).trans P.graph_carrier

theorem ports_carrier (P : MeshPatch E3) : P.ports ⊆ P.carrier := by
  rintro _ ⟨i,b,rfl⟩
  have t : portParam b ∈ Icc (0:ℝ) 1 := by cases b <;> norm_num [portParam]
  exact side_carrier P i ((P.X.arc_pl i).bijOn.mapsTo t)

structure Layout (d N : ℕ) (T : MeshPatch E3) (b : TargetCut T) (H : E3 → E3) where
  embed : MeshPlane → E3
  draw : E3 → MeshPlane
  ep : IsPLHomeomorphOn embed square (T.X.disk b.c)
  rim : embed '' frontier square=T.rim b.c
  dp : IsPLHomeomorphOn draw (patchAt d N T b H).carrier square
  pointwise : EqOn (embed ∘ draw) (H ∘ back (N+36)) (patchAt d N T b H).carrier
  cover : (⋃ w : Region d (N+36) T H b.c, draw '' body w.val.val)=square
  cells : ∀ w : Region d (N+36) T H b.c, IsPLBall 2 (draw '' body w.val.val) ∧
    frontier (draw '' body w.val.val)=draw '' (skel 2 ∩ body w.val.val) ∧
    Disjoint (interior (draw '' body w.val.val)) (draw '' (patchAt d N T b H).graph)
  graph : embed '' (draw '' (patchAt d N T b H).graph)=T.X.disk b.c ∩ H '' (A d).skeleton (N+36)
  ports : embed '' (draw '' (patchAt d N T b H).ports)=T.X.disk b.c ∩ H '' (A d).vertices (N+36)
  face : ∀ w : Region d (N+36) T H b.c, embed '' (draw '' body w.val.val)=H '' (A d).closedFace (N+36) w.val
  paths : BoundaryPaths d N T b H embed
  support : Parent → MeshPlane → Set MeshPlane
  parent : ∀ w : Region d (N+36) T H b.c, ∃ p : Parent,
    draw '' body w.val.val ⊆ regionalBody g (d+8+(N+27)+9) square (placement d H embed) p ∧
      ∃ v, ∀ x ∈ draw '' body w.val.val, v ∈ support p x
  onEdge : ∀ p (s : OldEdge (d+8+(N+27)) (placement d H embed)) x,
    x ∈ regionalBody g (d+8+(N+27)+9) square (placement d H embed) p →
      x ∈ edge _ _ s → support p x ⊆ edge _ _ s

theorem actual (d N : ℕ) (T : MeshPatch E3) (b : TargetCut T) (H : E3 → E3)
    (home : IsPLHomeomorphOn H (A d).carrier (A d).carrier) (car : T.carrier=(A d).carrier)
    (gr : T.graph ⊆ H '' (A d).skeleton N) (pv : T.ports ⊆ H '' (A d).vertices N) :
    Nonempty (Layout d N T b H) := by
  classical
  let j := N+36
  let P := patchAt d N T b H
  letI := finite_wall_faces g d j
  let F (w : Region d j T H b.c) := w.val.val
  let inj : Function.Injective F := Subtype.val_injective.comp Subtype.val_injective
  have placed : IsPLHomeomorphOn H (A d).carrier T.carrier := car.symm ▸ home
  obtain ⟨rawPL,rg,rv,rc⟩ := regional_drawing d j N (by dsimp [j]; omega) T H placed gr b.c
  obtain ⟨p,hp⟩ := square_ball
  let embed := T.X.chart b.c ∘ Function.invFunOn p (stdSimplex ℝ (Fin 3))
  have ep : IsPLHomeomorphOn embed square (T.X.disk b.c) := hp.symm.trans (T.X.chart_pl b.c)
  have rim : embed '' frontier square=T.rim b.c := by
    rw [←hp.image_stdSimplexBoundary_eq_frontier (n := 1),←Set.image_comp]
    exact (hp.trans ep).image_stdSimplexBoundary_congr (T.X.chart_pl b.c)
  let draw := Function.invFunOn embed square ∘ (H ∘ back j)
  have dp : IsPLHomeomorphOn draw P.carrier square := rawPL.trans ep.symm
  have pw : EqOn (embed ∘ draw) (H ∘ back j) P.carrier :=
    fun _ hx => ep.bijOn.invOn_invFunOn.2 (rawPL.bijOn.mapsTo hx)
  have act (S : Set E3) (sub : S ⊆ P.carrier) : embed '' (draw '' S)=(H ∘ back j) '' S := by
    rw [←Set.image_comp]
    exact (pw.mono sub).image_eq
  have whole (w : Region d j T H b.c) : body (F w) ⊆ P.carrier :=
    subset_iUnion (fun v => body (F v)) w
  have cells (w : Region d j T H b.c) : IsPLBall 2 (draw '' body (F w)) ∧
      frontier (draw '' body (F w))=draw '' (skel 2 ∩ body (F w)) ∧
      Disjoint (interior (draw '' body (F w))) (draw '' P.graph) := by
    obtain ⟨q,hq,qr⟩ := disk_data (F w)
    have rb : IsPLBall 2 (body (F w)) := ⟨q,hq⟩
    have pl := dp.restrict rb.isPolyhedron (whole w)
    have fr : frontier (draw '' body (F w))=draw '' (skel 2 ∩ body (F w)) := calc
      _ = (draw ∘ q) '' stdSimplexBoundary 2 := ((hq.trans pl).image_stdSimplexBoundary_eq_frontier (n := 1)).symm
      _ = draw '' (q '' stdSimplexBoundary 2) := Set.image_comp _ _ _
      _ = _ := congrArg (fun S : Set E3 => draw '' S) qr
    refine ⟨rb.of_isPLHomeomorphOn pl,fr,disjoint_left.mpr ?_⟩
    rintro y hy ⟨x,hx,ex⟩
    obtain ⟨z,hz,ez⟩ := interior_subset hy
    have zx := dp.bijOn.injOn (whole w hz) (P.graph_carrier hx) (ez.trans ex.symm)
    have hit : y ∈ frontier (draw '' body (F w)) := fr.symm.subset
      ⟨x,⟨patch_graph F inj hx,zx ▸ hz⟩,ex⟩
    exact (mem_interior_iff_notMem_frontier (interior_subset hy)).mp hy hit
  have cover : (⋃ w : Region d j T H b.c, draw '' body (F w))=square :=
    Set.image_iUnion.symm.trans dp.image_eq
  have faces (w : Region d j T H b.c) := (act _ (whole w)).trans (rc w)
  obtain ⟨Q⟩ := paths_for_chart d N T b H home car gr pv embed ep rim
  obtain ⟨supp,parent,onEdge⟩ := for_chart d (N+27) 0 T H placed b.c embed ep draw
    (fun w => (subset_iUnion (fun v : Region d j T H b.c => draw '' body (F v)) w).trans cover.subset) faces
  exact ⟨⟨embed,draw,ep,rim,dp,pw,cover,cells,(act _ P.graph_carrier).trans rg,
    (act _ (ports_carrier P)).trans rv,faces,Q,supp,parent,onEdge⟩⟩

variable {d N : ℕ} {T : MeshPatch E3} {b : TargetCut T} {H : E3 → E3} (D : Layout d N T b H)

set_option maxRecDepth 4000 in
theorem pointwise_toRaw :
    EqOn (D.embed ∘ D.draw) (H ∘ (toRaw d (N+36)).symm) (patchAt d N T b H).carrier := by
  intro x hx
  apply (D.pointwise hx).trans
  apply congrArg H
  apply (toRaw d (N+36)).injective
  change coords g (d+8+(N+36)) (position d (back (N+36) x)) =
    toRaw d (N+36) ((toRaw d (N+36)).symm x)
  rw [placed_coordinate,forward_back,Homeomorph.apply_symm_apply]

set_option maxRecDepth 4000 in
/-- A raw regional edge with this row has exactly the specified physical
image under the chosen square drawing. -/
theorem side_image (i : (patchAt d N T b H).I) (e : EdgeAt d (N+36)) (same : i.val=e.val) :
    D.embed '' (D.draw '' (patchAt d N T b H).X.side i)=H '' edgeSet d (N+36) e := by
  let j := N+36
  let P := patchAt d N T b H
  have sides : P.X.side i=(rawPatch d j).X.side e :=
    congrArg (fun r => body r) same
  have points (x : E3) : toRaw d j x=forward j x := placed_coordinate d j x
  rw [←Set.image_comp,(D.pointwise.mono (side_carrier P i)).image_eq,sides]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨back j x,(mem_edgeSet d j e _).mp ?_,rfl⟩
    rwa [points,forward_back]
  · rintro ⟨x,hx,rfl⟩
    refine ⟨toRaw d j x,(mem_edgeSet d j e x).mpr hx,?_⟩
    change H (back j (toRaw d j x))=H x
    rw [points,back_forward]

theorem ordered_side (s : SquareSide) (W : Ordered D.paths s) (i : Fin W.word.n) :
    D.embed '' (D.draw '' (patchAt d N T b H).X.side (W.index i))=
      arc D.paths s '' Icc (W.word.knot i.castSucc) (W.word.knot i.succ) :=
  (side_image D (W.index i) (W.word.edge i) (W.row i)).trans (W.full i).symm

end RauzyN4.R148CoherentRegionalDrawing
