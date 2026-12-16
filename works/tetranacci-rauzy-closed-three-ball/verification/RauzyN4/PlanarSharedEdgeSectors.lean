import RauzyN4.PlanarSharedEdgeSubdivision
import RauzyN4.BingMarkedSquareCharts

/-! Endpoints lying on two distinct square sides occur in different open
subedges after the simultaneous split at all four physical corners. -/
noncomputable section
open Set DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.PlanarSharedEdgeSectors
open PlanarMesh PlanarSharedCutIntervals PlanarSharedEdgeSubdivision
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
set_option autoImplicit false

/-- Every nonport on a specified actual disk rim lies strictly inside an
incident oriented edge. -/
theorem on_open_edge (T : MeshPatch E) (c : T.C) {x : E} (hr : x ∈ T.rim c) (hn : x ∉ T.ports) :
    ∃ i, T.rims c i ∧ ∃ t ∈ Ioo (0:ℝ) 1, T.X.arc i t = x := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp ((T.X.rim c).subset hr)
  obtain ⟨t,ht,et⟩ := (T.X.arc_pl i.val).bijOn.surjOn hi
  have n0 : t ≠ 0 := by rintro rfl; exact hn ⟨i.val,false,et.symm⟩
  have n1 : t ≠ 1 := by rintro rfl; exact hn ⟨i.val,true,et.symm⟩
  exact ⟨i.val,i.property,t,⟨lt_of_le_of_ne ht.1 n0.symm,lt_of_le_of_ne ht.2 n1⟩,et⟩

theorem open_piece_avoids (T : MeshPatch E) (K : Finset E) (w : Piece T K)
    {t : ℝ} (ht : t ∈ Ioo 0 1) : (refineSharedEdges T K).X.arc w t ∉ K := by
  intro h
  have h' := w.2.param_mem_open ht
  have bound (s : Gap (parameters T K w.1)) (x : ℝ) (hx : x ∈ Icc s.left s.right) : x ∈ Icc 0 1 := by
    have inside (r : ℝ) (hr : r ∈ parameters T K w.1) : r ∈ Icc 0 1 := by
      rcases (mem_parameters T K w.1 r).mp hr with rfl | rfl | e
      · exact ⟨le_rfl,zero_le_one⟩
      · exact ⟨zero_le_one,le_rfl⟩
      · exact e.1
    exact ⟨(inside _ s.left_mem).1.trans hx.1,hx.2.trans (inside _ s.right_mem).2⟩
  have u := bound w.2 _ ⟨h'.1.le,h'.2.le⟩
  exact w.2.property.2 _ ((mem_parameters _ _ _ _).mpr (Or.inr (Or.inr ⟨u,h⟩))) h'.1 h'.2

/-- Closed sectors may meet only at the supplied marked points. Connectedness
of a single open subedge puts it in one sector. -/
theorem distinct_edges_of_sectors {S : Type*} [Finite S] (T : MeshPatch E) (K : Finset E)
    (c : T.C) (sector : S → Set E) (closed : ∀ s, IsClosed (sector s))
    (cover : T.rim c ⊆ ⋃ s, sector s) (seams : ∀ s u, s ≠ u → sector s ∩ sector u ⊆ (↑K : Set E))
    {s v : S} (sv : s ≠ v) {x y : E} (rx : x ∈ T.rim c) (ry : y ∈ T.rim c)
    (hx : x ∈ sector s) (hy : y ∈ sector v) (nx : x ∉ (refineSharedEdges T K).ports)
    (ny : y ∉ (refineSharedEdges T K).ports) :
    ∃ (i j : (refineSharedEdges T K).I), i ≠ j ∧
      (refineSharedEdges T K).rims c i ∧ (refineSharedEdges T K).rims c j ∧
      (∃ t ∈ Ioo (0:ℝ) 1, (refineSharedEdges T K).X.arc i t = x) ∧
      ∃ t ∈ Ioo (0:ℝ) 1, (refineSharedEdges T K).X.arc j t = y := by
  classical
  let R := refineSharedEdges T K
  obtain ⟨i,ri,t,ht,et⟩ := on_open_edge R c rx nx
  obtain ⟨j,rj,u,hu,eu⟩ := on_open_edge R c ry ny
  refine ⟨i,j,?_,ri,rj,⟨t,ht,et⟩,u,hu,eu⟩
  rintro rfl
  let Q := R.X.arc i '' Ioo (0:ℝ) 1
  let rest := ⋃ a : {a : S // a ≠ s}, sector a.val
  have con : IsConnected Q := (isConnected_Ioo (show (0:ℝ)<1 by norm_num)).image _
    ((R.X.arc_pl i).isPiecewiseAffineOn.continuousOn.mono Ioo_subset_Icc_self)
  have sub (y : E) (hy : y ∈ Q) : y ∈ T.rim c := by
    obtain ⟨h,hh,eq⟩ := hy
    exact (R.X.rim c).symm.subset (mem_iUnion.mpr ⟨⟨i,ri⟩,
      eq ▸ (R.X.arc_pl i).bijOn.mapsTo ⟨hh.1.le,hh.2.le⟩⟩)
  have both : Q ⊆ sector s ∪ rest := by
    intro p hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cover (sub p hp))
    by_cases e : i=s
    · exact Or.inl (e ▸ hi)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨i,e⟩,hi⟩)
  obtain ⟨p,hp,hs,hh⟩ := isPreconnected_closed_iff.1 con.isPreconnected _ _ (closed s)
    (isClosed_iUnion_of_finite (fun k : {a : S // a≠s} => closed k.val)) both
    ⟨x,⟨t,ht,et⟩,hx⟩ ⟨y,⟨u,hu,eu⟩,mem_iUnion.mpr ⟨⟨v,sv.symm⟩,hy⟩⟩
  obtain ⟨b,hb⟩ := mem_iUnion.mp hh
  obtain ⟨r,hr,rfl⟩ := hp
  exact open_piece_avoids T K i hr (seams s b.val b.property.symm ⟨hs,hb⟩)

abbrev SquareSide := Bool × Bool

def side : SquareSide → Set (ℝ × ℝ)
  | (false,b) => {portParam b} ×ˢ Icc 0 1
  | (true,b) => Icc 0 1 ×ˢ {portParam b}

def fourCorners : Set (ℝ × ℝ) := ({0,1} : Set ℝ) ×ˢ ({0,1} : Set ℝ)

private theorem sides_compact (s : SquareSide) : IsCompact (side s) := by
  rcases s with ⟨i,b⟩
  cases i
  · exact isCompact_singleton.prod isCompact_Icc
  · exact isCompact_Icc.prod isCompact_singleton

private theorem port_bounds (b : Bool) : portParam b ∈ Icc (0:ℝ) 1 := by
  cases b <;> norm_num [portParam]

private theorem side_sub_square (s : SquareSide) : side s ⊆ BingMarkedSquareCharts.square := by
  rcases s with ⟨i,b⟩
  cases i
  · rintro ⟨x,y⟩ ⟨e,hy⟩
    exact ⟨(mem_singleton_iff.mp e).symm ▸ port_bounds b,hy⟩
  · rintro ⟨x,y⟩ ⟨hx,e⟩
    exact ⟨hx,(mem_singleton_iff.mp e).symm ▸ port_bounds b⟩

theorem side_seams (s t : SquareSide) (hne : s ≠ t) : side s ∩ side t ⊆ fourCorners := by
  rcases s with ⟨b,c⟩
  rcases t with ⟨d,e⟩
  rintro ⟨x,y⟩ ⟨hs,ht⟩
  cases b <;> cases c <;> cases d <;> cases e <;>
    simp_all [side,portParam,fourCorners,Set.mem_prod] <;> aesop

theorem square_frontier : frontier BingMarkedSquareCharts.square = ⋃ s, side s := by
  have closed : IsClosed BingMarkedSquareCharts.square := isClosed_Icc.prod isClosed_Icc
  rw [frontier,closed.closure_eq]
  have inter : interior BingMarkedSquareCharts.square = Ioo (0:ℝ) 1 ×ˢ Ioo 0 1 := by
    rw [BingMarkedSquareCharts.square,interior_prod_eq,interior_Icc]
  rw [inter]
  ext z
  rcases z with ⟨x,y⟩
  rw [mem_iUnion]
  constructor
  · rintro ⟨⟨hx,hy⟩,h⟩
    by_cases x0 : x=0
    · exact ⟨(false,false),x0,hy⟩
    by_cases x1 : x=1
    · exact ⟨(false,true),x1,hy⟩
    by_cases y0 : y=0
    · exact ⟨(true,false),hx,y0⟩
    by_cases y1 : y=1
    · exact ⟨(true,true),hx,y1⟩
    exact (h ⟨⟨lt_of_le_of_ne hx.1 (Ne.symm x0),lt_of_le_of_ne hx.2 x1⟩,
      ⟨lt_of_le_of_ne hy.1 (Ne.symm y0),lt_of_le_of_ne hy.2 y1⟩⟩).elim
  · rintro ⟨⟨i,b⟩,hs⟩
    refine ⟨side_sub_square _ hs,?_⟩
    cases i <;> cases b <;> simp_all [side,portParam,Set.mem_prod]

/-- In the marked square chart, points on distinct closed sides away from
all refined endpoints have different shared edge labels. This returns the
indices and both interior parameters required by `TargetCut`. -/
theorem square_cut_ports (T : MeshPatch E) (K : Finset E) (c : T.C) (q : (ℝ × ℝ) → E)
    (hq : IsPLHomeomorphOn q BingMarkedSquareCharts.square (T.X.disk c))
    (marked : q '' fourCorners ⊆ (↑K : Set E)) {s t : SquareSide} (st : s ≠ t)
    {x y : ℝ × ℝ} (hx : x ∈ side s) (hy : y ∈ side t)
    (nx : q x ∉ (refineSharedEdges T K).ports) (ny : q y ∉ (refineSharedEdges T K).ports) :
    ∃ i j : (refineSharedEdges T K).I, i ≠ j ∧
      (refineSharedEdges T K).rims c i ∧ (refineSharedEdges T K).rims c j ∧
      (∃ r ∈ Ioo (0:ℝ) 1, (refineSharedEdges T K).X.arc i r = q x) ∧
      ∃ r ∈ Ioo (0:ℝ) 1, (refineSharedEdges T K).X.arc j r = q y := by
  let sector (i : SquareSide) := q '' side i
  have rim : T.rim c = ⋃ i, sector i := by
    rw [MeshPatch.rim,← BingMarkedSquareCharts.square_chart_boundary (T.X.chart_pl c) hq,
      square_frontier,Set.image_iUnion]
  have cl (i : SquareSide) : IsClosed (sector i) := ((sides_compact i).image_of_continuousOn
    (hq.isPiecewiseAffineOn.continuousOn.mono (side_sub_square i))).isClosed
  have seam (i j : SquareSide) (ne : i≠j) : sector i ∩ sector j ⊆ (↑K : Set E) := by
    rintro p ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩
    have eq := hq.bijOn.injOn (side_sub_square i ha) (side_sub_square j hb) (ea.trans eb.symm)
    exact marked ⟨a,side_seams i j ne ⟨ha,eq.symm ▸ hb⟩,ea⟩
  have px : q x ∈ sector s := ⟨x,hx,rfl⟩
  have py : q y ∈ sector t := ⟨y,hy,rfl⟩
  exact distinct_edges_of_sectors T K c sector cl rim.subset seam st
    (rim.symm.subset (mem_iUnion.mpr ⟨s,px⟩)) (rim.symm.subset (mem_iUnion.mpr ⟨t,py⟩)) px py nx ny

end RauzyN4.PlanarSharedEdgeSectors
