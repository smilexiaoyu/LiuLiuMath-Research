import RauzyN4.R148RegionalBoundaryChains
import RauzyN4.PlanarOriginalSideGate

/-! Transfer both original closed gates to the same planar old-edge system
as the parent support, keeping their strictly interior interval parameters.
The target cut supplies all side-incidence evidence internally. -/
noncomputable section
open Set Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.R148RegionalGatePlacement
open PlanarMesh PlanarOriginalGlobalPatch PlanarOriginalWallLevels PlanarOriginalRegionalSupport
open PlanarOriginalFixedReference PlanarOriginalRegionalTrace PlanarOriginalSideGate R148RegionalWallDrawing
open R148PlanarRestartGeometry R148PlanarRestartSupport R148LiteralFrameRealization
open BingLiteralPLFrameRealization BingPhysicalColouredTileTransport
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

private theorem ref_edge_in (d m : ℕ) (a : EdgeAt d m) :
    edgeSet d m a ⊆ (A d).carrier := by
  obtain ⟨w,hw⟩ := a.property
  intro x hx
  apply (A d).faces_in m w
  exact (whole_iff g (d+8+m) w.val (position d x)).mpr (fun s hs => hx s (hw hs))

private theorem open_rim_side (T : MeshPatch E3) (c : T.C) (i : T.I)
    {x : ℝ} (inside : x ∈ Ioo (0:ℝ) 1) (atRim : T.X.arc i x ∈ T.rim c) : T.rims c i := by
  obtain ⟨w,hw⟩ := mem_iUnion.mp ((T.X.rim c).subset atRim)
  obtain ⟨y,hy,ey⟩ := (T.X.arc_pl w.val).bijOn.surjOn hw
  by_cases same : i = w.val
  · exact same.symm ▸ w.property
  obtain ⟨b,eb⟩ := (T.X.edge_inter i w.val same x ⟨inside.1.le,inside.2.le⟩ y hy ey.symm).1
  cases b <;> simp [portParam] at eb <;> rcases inside with ⟨xl,xr⟩ <;> linarith

theorem cut_rim_sides {T : MeshPatch E3} (b : TargetCut T) : T.rims b.c b.i ∧ T.rims b.c b.j := by
  have left : b.curve 0 ∈ T.rim b.c := (b.boundary.symm.subset (by simp)).2
  have right : b.curve 1 ∈ T.rim b.c := (b.boundary.symm.subset (by simp)).2
  exact ⟨open_rim_side T b.c b.i b.pin (b.first ▸ left),
    open_rim_side T b.c b.j b.qin (b.last ▸ right)⟩

set_option maxRecDepth 4000 in
structure GateOn (d N : ℕ) (T : MeshPatch E3) (H : E3 → E3) (embed : MeshPlane → E3)
    (i : T.I) where
  id : OldEdge (d+8+(N+27)) (placement d H embed)
  u : ℝ
  v : ℝ
  left_pos : 0 < u
  proper : u < v
  right_lt : v < 1
  image_eq : embed '' edge _ _ id = T.X.arc i '' Icc u v
  in_rim : edge _ _ id ⊆ frontier square
  left_vertex : T.X.arc i u ∈ H '' (A d).vertices (N+27)
  right_vertex : T.X.arc i v ∈ H '' (A d).vertices (N+27)

set_option maxRecDepth 4000 in
theorem gate_on (d N : ℕ) (T : MeshPatch E3) (H : E3 → E3)
    (home : IsPLHomeomorphOn H (A d).carrier (A d).carrier) (car : T.carrier=(A d).carrier)
    (gr : T.graph ⊆ H '' (A d).skeleton N) (pv : T.ports ⊆ H '' (A d).vertices N)
    (c : T.C) (i : T.I) (on : T.rims c i) (embed : MeshPlane → E3)
    (ep : IsPLHomeomorphOn embed square (T.X.disk c)) (rim : embed '' frontier square=T.rim c) :
    Nonempty (GateOn d N T H embed i) := by
  let M := N+27
  let k := d+8+M
  let φ := placement d H embed
  let inv := Function.invFunOn H (A d).carrier
  obtain ⟨a,u,v,hu,uv,hv,eqn,left,right,_⟩ := actual_side_gate d N T H home car gr pv i
  let f := T.X.arc i
  let W := edgeSet d M a
  let r := edgeRow d M a
  have inW : W ⊆ (A d).carrier := ref_edge_in d M a
  have sideRim : f '' Icc u v ⊆ T.rim c := by
    rintro _ ⟨t,ht,rfl⟩
    apply (T.X.rim c).symm.subset
    exact mem_iUnion.mpr ⟨⟨i,on⟩,(T.X.arc_pl i).bijOn.mapsTo ⟨hu.le.trans ht.1,ht.2.trans hv.le⟩⟩
  have Wdisk : H '' W ⊆ T.X.disk c := eqn.subset.trans (sideRim.trans (T.rim_disk c))
  have id_in : oldSet g k r.val ⊆ φ '' square := by
    intro p hp
    let z := (position d).symm p
    have wz : z ∈ W := by
      change position d ((position d).symm p) ∈ oldSet g k r.val
      rwa [Homeomorph.apply_symm_apply]
    obtain ⟨x,hx,ex⟩ := ep.bijOn.surjOn (Wdisk (mem_image_of_mem H wz))
    refine ⟨x,hx,?_⟩
    change position d (inv (embed x)) = p
    rw [ex,show inv (H z)=z from home.bijOn.invOn_invFunOn.1 (inW wz)]
    exact (position d).apply_symm_apply p
  let id : OldEdge k φ := ⟨r,id_in⟩
  have embed_in {x : MeshPlane} (hx : x ∈ square) : embed x ∈ (A d).carrier :=
    car.subset (subset_iUnion T.X.disk c (ep.bijOn.mapsTo hx))
  have image_eq : embed '' edge k φ id = f '' Icc u v := by
    rw [←eqn]
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨inv (embed x),hx.2,home.bijOn.invOn_invFunOn.2 (embed_in hx.1)⟩
    · rintro _ ⟨z,wz,rfl⟩
      obtain ⟨x,hx,ex⟩ := ep.bijOn.surjOn (Wdisk (mem_image_of_mem H wz))
      refine ⟨x,⟨hx,?_⟩,ex⟩
      change position d (inv (embed x)) ∈ oldSet g k r.val
      rwa [ex,show inv (H z)=z from home.bijOn.invOn_invFunOn.1 (inW wz)]
  have fs : frontier square ⊆ square := square_ball.isPolyhedron.isClosed.frontier_subset
  have onRim : edge k φ id ⊆ frontier square := by
    intro x hx
    obtain ⟨y,hy,ey⟩ := rim.symm.subset (sideRim (image_eq.subset (mem_image_of_mem embed hx)))
    exact ep.bijOn.injOn (fs hy) hx.1 ey ▸ hy
  exact ⟨⟨id,u,v,hu,uv,hv,image_eq,onRim,left,right⟩⟩

theorem inside_side {d N : ℕ} {T : MeshPatch E3} {H : E3 → E3} {embed : MeshPlane → E3}
    {i : T.I} (L : GateOn d N T H embed i) {x : MeshPlane} (hx : x ∈ edge _ _ L.id) :
    ∃ t ∈ Ioo (0:ℝ) 1, embed x=T.X.arc i t := by
  obtain ⟨t,ht,et⟩ := L.image_eq.subset (mem_image_of_mem embed hx)
  exact ⟨t,⟨L.left_pos.trans_le ht.1,ht.2.trans_lt L.right_lt⟩,et.symm⟩

abbrev Trace (d m : ℕ) (T : MeshPatch E3) (H : E3 → E3) (i : T.I) :=
  SideWord (edgeGraph (rawPatch d m)) (toRaw d m ∘ Function.invFunOn H (A d).carrier ∘ T.X.arc i)

set_option maxRecDepth 4000 in
/-- At the middle level and at every later level both gate ends are
knots in the actual ordered side word. Each whole successive edge is
before the gate, wholly in it, or after it. -/
theorem gate_subword (d N q : ℕ) (T : MeshPatch E3) (H : E3 → E3)
    (home : IsPLHomeomorphOn H (A d).carrier (A d).carrier) (car : T.carrier=(A d).carrier)
    (gr : T.graph ⊆ H '' (A d).skeleton N) (pv : T.ports ⊆ H '' (A d).vertices N)
    {embed : MeshPlane → E3} {i : T.I} (G : GateOn d N T H embed i) :
    ∃ (W : Trace d (N+27+q) T H i) (l r : Fin (W.n+1)),
      l<r ∧ W.knot l=G.u ∧ W.knot r=G.v ∧ ∀ k : Fin W.n,
        W.knot k.succ≤G.u ∨ (G.u≤W.knot k.castSucc ∧ W.knot k.succ≤G.v) ∨ G.v≤W.knot k.castSucc := by
  let m := N+27+q
  have nm : N≤ m := by dsimp [m]; omega
  obtain ⟨W⟩ := actual_side_word d m T i H home car
    (gr.trans (image_mono ((A d).skel_mono nm))) (pv.trans (image_mono ((A d).vert_mono nm)))
  have knot {t : ℝ} (ht : t∈Icc (0:ℝ) 1) (v : T.X.arc i t ∈ H '' (A d).vertices (N+27)) :
      ∃ k, W.knot k=t := by
    apply (W.allVertices t ht).mp
    obtain ⟨x,hx,ex⟩ := v
    change toRaw d m (Function.invFunOn H (A d).carrier (T.X.arc i t)) ∈ (rawPatch d m).ports
    rw [←ex,home.bijOn.invOn_invFunOn.1 hx.1]
    exact raw_ports d m ((A d).vert_mono (by dsimp [m]; omega) hx)
  obtain ⟨l,el⟩ := knot ⟨G.left_pos.le,G.proper.le.trans G.right_lt.le⟩ G.left_vertex
  obtain ⟨r,er⟩ := knot ⟨G.left_pos.le.trans G.proper.le,G.right_lt.le⟩ G.right_vertex
  have lr : l<r := by
    by_contra! opposite
    have h := W.strict.monotone opposite
    rw [el,er] at h
    exact G.proper.not_ge h
  refine ⟨W,l,r,lr,el,er,?_⟩
  intro k
  have adjacent (p : Fin (W.n+1)) (h : ¬ k.succ≤p) : p≤k.castSucc := by
    change ¬ k.val+1≤p.val at h
    change p.val≤k.val
    omega
  by_cases left : k.succ≤l
  · exact Or.inl (el ▸ W.strict.monotone left)
  by_cases mid : k.succ≤r
  · exact Or.inr (Or.inl ⟨el ▸ W.strict.monotone (adjacent l left),er ▸ W.strict.monotone mid⟩)
  · exact Or.inr (Or.inr (er ▸ W.strict.monotone (adjacent r mid)))

/-- Both sets are actual middle-level edges of the support for this
particular square. Every point of each meets the open-side reader test. -/
theorem cut_gates (d N : ℕ) (T : MeshPatch E3) (b : TargetCut T) (H : E3 → E3)
    (home : IsPLHomeomorphOn H (A d).carrier (A d).carrier) (car : T.carrier=(A d).carrier)
    (gr : T.graph ⊆ H '' (A d).skeleton N) (pv : T.ports ⊆ H '' (A d).vertices N)
    (embed : MeshPlane → E3) (ep : IsPLHomeomorphOn embed square (T.X.disk b.c))
    (rim : embed '' frontier square=T.rim b.c) :
    ∃ (L : GateOn d N T H embed b.i) (R : GateOn d N T H embed b.j),
      Disjoint (edge _ _ L.id) (edge _ _ R.id) := by
  obtain ⟨onL,onR⟩ := cut_rim_sides b
  obtain ⟨L⟩ := gate_on d N T H home car gr pv b.c b.i onL embed ep rim
  obtain ⟨R⟩ := gate_on d N T H home car gr pv b.c b.j onR embed ep rim
  refine ⟨L,R,disjoint_left.mpr ?_⟩
  intro x hxL hxR
  obtain ⟨t,ht,et⟩ := inside_side L hxL
  obtain ⟨u,hu,eu⟩ := inside_side R hxR
  obtain ⟨a,ha⟩ := (T.X.edge_inter b.i b.j b.distinct t ⟨ht.1.le,ht.2.le⟩
    u ⟨hu.1.le,hu.2.le⟩ (et.symm.trans eu)).1
  cases a <;> simp [portParam] at ha <;> rcases ht with ⟨lo,hi⟩ <;> linarith

/-- Exact rim coverage by complete members of the existing regional
support type. This includes all vertices, also at junctions of old sides. -/
theorem whole_rim (d m : ℕ) (T : MeshPatch E3) (H : E3 → E3)
    (home : IsPLHomeomorphOn H (A d).carrier (A d).carrier) (car : T.carrier=(A d).carrier)
    (gr : T.graph ⊆ H '' (A d).skeleton m) (pv : T.ports ⊆ H '' (A d).vertices m)
    (c : T.C) (embed : MeshPlane → E3) (ep : IsPLHomeomorphOn embed square (T.X.disk c))
    (rim : embed '' frontier square=T.rim c) :
    let k := d+8+m
    let φ := placement d H embed
    frontier square = ⋃ s : {s : OldEdge k φ // edge k φ s ⊆ frontier square}, edge k φ s.val := by
  let k := d+8+m
  let φ := placement d H embed
  have fs : frontier square ⊆ square := square_ball.isPolyhedron.isClosed.frontier_subset
  apply Subset.antisymm
  · intro x hx
    have physical := rim.subset (mem_image_of_mem embed hx)
    obtain ⟨i,hi⟩ := mem_iUnion.mp ((T.X.rim c).subset physical)
    obtain ⟨t,ht,et⟩ := (T.X.arc_pl i.val).bijOn.surjOn hi
    obtain ⟨n,_,ids,_,_,_,_,_,_,allEdges⟩ :=
      R148RegionalBoundaryChains.side_chain d m T H home car gr pv c embed ep i.val i.property
    obtain ⟨a,ha⟩ := mem_iUnion.mp (allEdges.subset ⟨fs hx,t,ht,et⟩)
    have sub : edge k φ (ids a) ⊆ frontier square := by
      intro y hy
      obtain ⟨hs,u,hu,eu⟩ := allEdges.symm.subset (mem_iUnion.mpr ⟨a,hy⟩)
      have yr : embed y ∈ T.rim c :=
        (T.X.rim c).symm.subset (mem_iUnion.mpr ⟨i,eu ▸ (T.X.arc_pl i.val).bijOn.mapsTo hu⟩)
      obtain ⟨z,hz,ez⟩ := rim.symm.subset yr
      exact ep.bijOn.injOn (fs hz) hs ez ▸ hz
    exact mem_iUnion.mpr ⟨⟨ids a,sub⟩,ha⟩
  · exact iUnion_subset fun s => s.property

/-- One unconditionally produced square for a supplied genuine cut and
restart. The raw patch maps onto the whole square. All fine face, graph
and port fields, both strict middle gates, the complete middle rim and
the nine-level body support use these exact same two maps. -/
theorem actual_cut_drawing (d N : ℕ) (T : MeshPatch E3) (b : TargetCut T) (H : E3 → E3)
    (home : IsPLHomeomorphOn H (A d).carrier (A d).carrier) (car : T.carrier=(A d).carrier)
    (gr : T.graph ⊆ H '' (A d).skeleton N) (pv : T.ports ⊆ H '' (A d).vertices N) :
    ∃ (embed : MeshPlane → E3) (draw : E3 → MeshPlane),
      IsPLHomeomorphOn embed square (T.X.disk b.c) ∧ embed '' frontier square = T.rim b.c ∧
      IsPLHomeomorphOn draw (regionalPatch d ((N+27)+9) T H b.c).carrier square ∧
      (⋃ w : Region d ((N+27)+9) T H b.c, draw '' body w.val.val) = square ∧
      (∀ w : Region d ((N+27)+9) T H b.c, IsPLBall 2 (draw '' body w.val.val) ∧
        frontier (draw '' body w.val.val) = draw '' (skel 2 ∩ body w.val.val) ∧
        Disjoint (interior (draw '' body w.val.val)) (draw '' (regionalPatch d ((N+27)+9) T H b.c).graph)) ∧
      embed '' (draw '' (regionalPatch d ((N+27)+9) T H b.c).graph) = T.X.disk b.c ∩ H '' (A d).skeleton ((N+27)+9) ∧
      embed '' (draw '' (regionalPatch d ((N+27)+9) T H b.c).ports) = T.X.disk b.c ∩ H '' (A d).vertices ((N+27)+9) ∧
      (∀ w : Region d ((N+27)+9) T H b.c, embed '' (draw '' body w.val.val) = H '' (A d).closedFace ((N+27)+9) w.val) ∧
      (frontier square = ⋃ s : {s : OldEdge (d+8+(N+27)) (placement d H embed) // edge (d+8+(N+27)) (placement d H embed) s ⊆ frontier square}, edge (d+8+(N+27)) (placement d H embed) s.val) ∧
      ∃ (L : GateOn d N T H embed b.i) (R : GateOn d N T H embed b.j),
        Disjoint (edge (d+8+(N+27)) (placement d H embed) L.id) (edge (d+8+(N+27)) (placement d H embed) R.id) ∧ ∃ support : Parent → MeshPlane → Set MeshPlane,
          (∀ w : Region d ((N+27)+9) T H b.c, ∃ p : Parent,
            draw '' body w.val.val ⊆ regionalBody g ((d+8+(N+27))+9) square (placement d H embed) p ∧
            ∃ v, ∀ x ∈ draw '' body w.val.val, v ∈ support p x) ∧
          ∀ p (s : OldEdge (d+8+(N+27)) (placement d H embed)) x, x ∈ regionalBody g ((d+8+(N+27))+9) square (placement d H embed) p →
            x ∈ edge (d+8+(N+27)) (placement d H embed) s → support p x ⊆ edge (d+8+(N+27)) (placement d H embed) s := by
  let M := N+27
  let j := M+9
  have mid : N≤M := by dsimp [M]; omega
  have hH : IsPLHomeomorphOn H (A d).carrier T.carrier := by rwa [car]
  obtain ⟨embed,draw,ep,rim,dp,cover,faces,graph,verts,cells⟩ :=
    planar_region d j N (by dsimp [j,M]; omega) T H hH gr b.c
  have inside (w : Region d j T H b.c) : draw '' body w.val.val ⊆ square :=
    (subset_iUnion (fun a : Region d j T H b.c => draw '' body a.val.val) w).trans cover.subset
  obtain ⟨L,R,gates⟩ := cut_gates d N T b H home car gr pv embed ep rim
  have rimOld := whole_rim d M T H home car
    (gr.trans (image_mono ((A d).skel_mono mid))) (pv.trans (image_mono ((A d).vert_mono mid)))
    b.c embed ep rim
  exact ⟨embed,draw,ep,rim,dp,cover,faces,graph,verts,cells,rimOld,L,R,gates,
    for_chart d M 0 T H hH b.c embed ep draw inside cells⟩

end RauzyN4.R148RegionalGatePlacement
