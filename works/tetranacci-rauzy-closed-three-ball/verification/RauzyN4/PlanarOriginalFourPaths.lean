import RauzyN4.PlanarOriginalGateSquare

/-! Complete old-row unions on the four sides of a restarted region.
All four chains use the same prior H and the same physical gate chart. -/
noncomputable section
open Set Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.PlanarOriginalFourPaths
open PlanarMesh PlanarSharedEdgeSectors PlanarOriginalFixedReference PlanarOriginalWallLevels
open PlanarOriginalRegionalTrace PlanarOriginalSideGate PlanarOriginalGateSquare
open R148LiteralFrameRealization R148ActualSphereCompactification BingLiteralPLFrameRealization
open BingPhysicalColouredTileTransport
set_option autoImplicit false
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem incident_of_open (P : MeshPatch E) (c : P.C) (i : P.I) {t : ℝ}
    (ht : t∈Ioo 0 1) (rim : P.X.arc i t ∈ P.rim c) : P.rims c i := by
  obtain ⟨e,hit⟩ := mem_iUnion.mp ((P.X.rim c).subset rim)
  obtain ⟨u,hu,eq⟩ := (P.X.arc_pl e.val).bijOn.surjOn hit
  by_cases same : i=e.val
  · exact same.symm ▸ e.property
  obtain ⟨b,hb⟩ := (P.X.edge_inter i e.val same t ⟨ht.1.le,ht.2.le⟩ u hu eq.symm).1
  cases b <;> first | exact (ht.1.ne' hb).elim | exact (ht.2.ne hb).elim

theorem cut_sides (T : MeshPatch E) (b : TargetCut T) :
    T.X.side b.i ⊆ T.rim b.c ∧ T.X.side b.j ⊆ T.rim b.c := by
  have a : b.curve 0∈T.rim b.c := (b.boundary.symm.subset (by simp)).2
  have z : b.curve 1∈T.rim b.c := (b.boundary.symm.subset (by simp)).2
  have ri := incident_of_open T b.c b.i b.pin (b.first ▸ a)
  have rj := incident_of_open T b.c b.j b.qin (b.last ▸ z)
  rw [MeshPatch.rim,T.X.rim]
  constructor
  · intro x hx
    exact mem_iUnion.mpr ⟨⟨b.i,ri⟩,hx⟩
  · intro x hx
    exact mem_iUnion.mpr ⟨⟨b.j,rj⟩,hx⟩

theorem actual_frame (d n : ℕ) (T : MeshPatch E3) (b : TargetCut T) (H : E3 → E3)
    (home : IsPLHomeomorphOn H (A d).carrier (A d).carrier) (car : T.carrier=(A d).carrier)
    (graph : T.graph ⊆ H '' (A d).skeleton n) (ports : T.ports ⊆ H '' (A d).vertices n) :
    ∃ (e f : EdgeAt d (n+27))
      (M : Frame (T.X.disk b.c) (T.rim b.c) (H '' edgeSet d (n+27) e) (H '' edgeSet d (n+27) f)),
      M.q '' fourCorners ⊆ H '' (A d).vertices (n+27) ∧
      H '' edgeSet d (n+27) e ⊆ T.X.arc b.i '' Ioo 0 1 ∧
      H '' edgeSet d (n+27) f ⊆ T.X.arc b.j '' Ioo 0 1 := by
  obtain ⟨e,u,v,hu,uv,hv,leq,ve0,ve1,_⟩ := actual_side_gate d n T H home car graph ports b.i
  obtain ⟨f,s,t,hs,st,ht,req,vf0,vf1,_⟩ := actual_side_gate d n T H home car graph ports b.j
  let α (p : ℝ) := T.X.arc b.i ((v-u)*p+u)
  let β (p : ℝ) := T.X.arc b.j ((t-s)*p+s)
  have ha : IsPLHomeomorphOn α (Icc 0 1) (H '' edgeSet d (n+27) e) := leq.symm ▸
    BingFourPointCirclePort.isPLHomeomorphOn_comp_mul_add_Icc (T.X.arc_pl b.i) hu.le uv hv.le
  have hb : IsPLHomeomorphOn β (Icc 0 1) (H '' edgeSet d (n+27) f) := req.symm ▸
    BingFourPointCirclePort.isPLHomeomorphOn_comp_mul_add_Icc (T.X.arc_pl b.j) hs.le st ht.le
  have li : Icc u v ⊆ Ioo (0:ℝ) 1 := fun _ h => ⟨hu.trans_le h.1,h.2.trans_lt hv⟩
  have ri : Icc s t ⊆ Ioo (0:ℝ) 1 := fun _ h => ⟨hs.trans_le h.1,h.2.trans_lt ht⟩
  have left := leq.subset.trans (image_mono li)
  have right := req.subset.trans (image_mono ri)
  have part (i : T.I) : T.X.arc i '' Ioo 0 1 ⊆ T.X.side i :=
    (image_mono Ioo_subset_Icc_self).trans (T.X.arc_pl i).image_eq.subset
  have dis : Disjoint (H '' edgeSet d (n+27) e) (H '' edgeSet d (n+27) f) := by
    apply disjoint_left.mpr
    intro x lx rx
    obtain ⟨p,hp,ep⟩ := left lx
    obtain ⟨q,hq,eq⟩ := right rx
    obtain ⟨k,hk⟩ := (T.X.edge_inter _ _ b.distinct p ⟨hp.1.le,hp.2.le⟩ q ⟨hq.1.le,hq.2.le⟩ (ep.trans eq.symm)).1
    cases k <;> first | exact hp.1.ne' hk | exact hp.2.ne hk
  obtain ⟨M,marks⟩ := gate_frame_marks (T.X.chart_pl b.c) ha hb
    (left.trans ((part b.i).trans (cut_sides T b).1)) (right.trans ((part b.j).trans (cut_sides T b).2)) dis
  refine ⟨e,f,M,?_,left,right⟩
  rw [marks]
  have e1 : (v-u)*1+u=v := by ring
  have f1 : (t-s)*1+s=t := by ring
  simp only [α,β,mul_zero,zero_add,e1,f1]
  exact union_subset (insert_subset ve0 (singleton_subset_iff.mpr ve1)) (insert_subset vf0 (singleton_subset_iff.mpr vf1))

private theorem knot_cover {m : ℕ} (hm : 0< m) (x : Fin (m+1) → ℝ) (mono : StrictMono x)
    (zero : x 0=0) (one : x (Fin.last m)=1) {t : ℝ} (ht : t∈Icc 0 1) :
    ∃ i : Fin m, t∈Icc (x i.castSucc) (x i.succ) := by
  classical
  let below := Finset.univ.filter (fun i : Fin (m+1) => x i≤t)
  have start : 0∈below := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [zero]; exact ht.1⟩
  let k := below.max' ⟨0,start⟩
  have kt : x k ≤ t := (Finset.mem_filter.mp (Finset.max'_mem below ⟨0,start⟩)).2
  by_cases last : k=Fin.last m
  · let i : Fin m := ⟨m-1,by omega⟩
    have il : i.succ=Fin.last m := Fin.ext (by dsimp [i]; omega)
    have top : t=1 := le_antisymm ht.2 (by simpa only [last,one] using kt)
    refine ⟨i,?_,?_⟩
    · rw [top,←one]
      exact mono.monotone (Fin.le_last _)
    · rw [top,il,one]
  · have small : k.val< m := by
      have := k.isLt
      by_contra n
      exact last (Fin.ext (by change k.val=m; omega))
    let i : Fin m := ⟨k.val,small⟩
    refine ⟨i,kt,?_⟩
    by_contra! h
    have nxt : i.succ∈below := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.le⟩
    have bad : i.succ≤k := Finset.le_max' _ _ nxt
    change k.val+1≤k.val at bad
    omega

set_option maxRecDepth 4000 in
/-- A marked full rim arc traces a union of entire literal old edges in
the source, then receives the very same H used in the regional drawing. -/
theorem path_union (d n : ℕ) (T : MeshPatch E3) (H : E3 → E3)
    (home : IsPLHomeomorphOn H (A d).carrier (A d).carrier) (car : T.carrier=(A d).carrier)
    (graph : T.graph ⊆ H '' (A d).skeleton n) (α : ℝ → E3)
    (hc : ContinuousOn α (Icc 0 1)) (hi : InjOn α (Icc 0 1)) (onGraph : α '' Icc 0 1⊆T.graph)
    (v0 : α 0∈H '' (A d).vertices n) (v1 : α 1∈H '' (A d).vertices n) :
    ∃ J : Set (EdgeAt d n), α '' Icc 0 1 = ⋃ i : J, H '' edgeSet d n i.val := by
  classical
  let inv := Function.invFunOn H (A d).carrier
  let γ := toRaw d n ∘ inv ∘ α
  let G := edgeGraph (rawPatch d n)
  letI := (rawPatch d n).fI
  have imageIn (t : ℝ) (ht : t∈Icc 0 1) : α t∈T.graph := onGraph (mem_image_of_mem α ht)
  have ok : MapsTo α (Icc 0 1) (A d).carrier := fun t ht => car.subset (T.graph_carrier (imageIn t ht))
  have pull {S : Set E3} (sub : S⊆(A d).carrier) {x : E3} (hx : x∈H '' S) : inv x∈S := by
    obtain ⟨y,hy,rfl⟩ := hx
    have undo : inv (H y) = y := home.bijOn.invOn_invFunOn.1 (sub hy)
    rw [undo]
    exact hy
  have cc := (toRaw d n).continuous.comp_continuousOn (home.symm.isPiecewiseAffineOn.continuousOn.comp hc ok)
  have ii : InjOn γ (Icc 0 1) := fun t ht u hu h =>
    hi ht hu (home.symm.bijOn.injOn (ok ht) (ok hu) ((toRaw d n).injective h))
  have gmem : γ '' Icc 0 1 ⊆ (rawPatch d n).graph := by
    rintro _ ⟨t,ht,rfl⟩
    exact raw_graph d n (pull ((A d).skel_in n) (graph (imageIn t ht)))
  obtain ⟨W⟩ := trace_all G γ cc ii gmem (raw_ports d n (pull (fun _ h => h.1) v0))
    (raw_ports d n (pull (fun _ h => h.1) v1))
  have kg (i : Fin (W.n+1)) : W.knot i∈Icc (0:ℝ) 1 :=
    ⟨W.first ▸ W.strict.monotone (Fin.zero_le i),W.last ▸ W.strict.monotone (Fin.le_last i)⟩
  have side (i : Fin W.n) : α '' Icc (W.knot i.castSucc) (W.knot i.succ)=H '' edgeSet d n (W.edge i) := by
    let J := Icc (W.knot i.castSucc) (W.knot i.succ)
    have unit : J⊆Icc (0:ℝ) 1 := Icc_subset_Icc (kg _).1 (kg _).2
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨inv (α t),(mem_edgeSet d n _ _).mp ((W.whole i).subset ⟨t,ht,rfl⟩),
        home.bijOn.invOn_invFunOn.2 (ok (unit ht))⟩
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨t,ht,eq⟩ := (W.whole i).symm.subset ((mem_edgeSet d n _ _).mpr hz)
      have e := (toRaw d n).injective eq
      exact ⟨t,ht,(home.bijOn.invOn_invFunOn.2 (ok (unit ht))).symm.trans (congrArg H e)⟩
  refine ⟨range W.edge,?_⟩
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨i,hit⟩ := knot_cover W.nonempty W.knot W.strict W.first W.last ht
    exact mem_iUnion.mpr ⟨⟨W.edge i,⟨i,rfl⟩⟩,(side i).subset ⟨t,hit,rfl⟩⟩
  · intro h
    obtain ⟨⟨e,he⟩,mem⟩ := mem_iUnion.mp h
    obtain ⟨i,rfl⟩ := he
    obtain ⟨t,ht,eq⟩ := (side i).symm.subset mem
    exact ⟨t,Icc_subset_Icc (kg _).1 (kg _).2 ht,eq⟩

/-- Both complementary closed paths are disjoint unions-of-rows in the
required sense. Each row in each path is present in its entirety. -/
theorem actual_four_paths (d n : ℕ) (T : MeshPatch E3) (b : TargetCut T) (H : E3 → E3)
    (home : IsPLHomeomorphOn H (A d).carrier (A d).carrier) (car : T.carrier=(A d).carrier)
    (graph : T.graph ⊆ H '' (A d).skeleton n) (ports : T.ports ⊆ H '' (A d).vertices n) :
    ∃ (e f : EdgeAt d (n+27))
      (M : Frame (T.X.disk b.c) (T.rim b.c) (H '' edgeSet d (n+27) e) (H '' edgeSet d (n+27) f))
      (J : Bool → Set (EdgeAt d (n+27))),
      (∀ k, M.path k = ⋃ i : J k, H '' edgeSet d (n+27) i.val) ∧
      Disjoint (M.path false) (M.path true) ∧
      T.rim b.c=(M.path false ∪ M.path true) ∪ (H '' edgeSet d (n+27) e ∪ H '' edgeSet d (n+27) f) ∧
      H '' edgeSet d (n+27) e ⊆ T.X.arc b.i '' Ioo 0 1 ∧ H '' edgeSet d (n+27) f ⊆ T.X.arc b.j '' Ioo 0 1 ∧
      M.q '' fourCorners ⊆ H '' (A d).vertices (n+27) := by
  obtain ⟨e,f,M,marks,le,ri⟩ := actual_frame d n T b H home car graph ports
  let G := boundaryGraph M.q M.pl
  have sides (k : Bool) : ∃ J : Set (EdgeAt d (n+27)), M.path k=⋃ i : J, H '' edgeSet d (n+27) i.val := by
    let s := transverse M.s k
    have ends (z : Bool) : G.arc s (portParam z) ∈ H '' (A d).vertices (n+27) := by
      apply marks
      apply mem_image_of_mem M.q
      rcases s with ⟨a,b'⟩
      cases a <;> cases b' <;> cases z <;> simp [line,portParam,fourCorners]
    obtain ⟨J,eq⟩ := path_union d (n+27) T H home car (graph.trans (image_mono ((A d).skel_mono (by omega : n≤n+27))))
      (G.arc s) (G.chart s).isPiecewiseAffineOn.continuousOn (G.chart s).bijOn.injOn
      ((G.chart s).image_eq.subset.trans (fun x hx =>
        (T.rim_graph b.c) (M.boundary.symm.subset (mem_iUnion.mpr ⟨s,hx⟩)))) (ends false) (ends true)
    exact ⟨J,(G.chart s).image_eq.symm.trans eq⟩
  choose J hj using sides
  exact ⟨e,f,M,J,hj,M.partition.2,M.partition.1,le,ri,marks⟩

end RauzyN4.PlanarOriginalFourPaths
