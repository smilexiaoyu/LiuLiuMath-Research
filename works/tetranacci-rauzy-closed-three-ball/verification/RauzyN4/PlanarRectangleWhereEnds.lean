import RauzyN4.PlanarCurrentRectanglePorts

/-! The side witnesses for a cut of an arbitrary current closed rectangle. All
four rectangle corners are existing shared ports. The cut is read on that patch. -/
noncomputable section
open Set DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.PlanarRectangleWhereEnds
open PlanarMesh PlanarSharedEdgeSectors PlanarCurrentRectanglePorts PlanarTargetRectangleStep
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
set_option autoImplicit false

private theorem open_off_ports (T : MeshPatch E) (i : T.I) {t : ℝ} (ht : t∈Ioo 0 1) :
    T.X.arc i t ∉ T.ports := by
  rintro ⟨j,b,h⟩
  have p : portParam b∈Icc (0:ℝ) 1 := by cases b <;> norm_num [portParam]
  have ei : ∃ a, t=portParam a := by
    by_cases ij : i=j
    · subst j
      exact ⟨b,(T.X.arc_pl i).bijOn.injOn ⟨ht.1.le,ht.2.le⟩ p h⟩
    · exact (T.X.edge_inter i j ij t ⟨ht.1.le,ht.2.le⟩ _ p h).1
  rcases ei with ⟨a,eq⟩
  cases a
  · exact ht.1.ne' eq
  · exact ht.2.ne eq

private theorem from_closed_sides (T : MeshPatch E) (c : T.C) (A B : Set E)
    (ca : IsClosed A) (cb : IsClosed B) (covers : T.rim c ⊆ A ∪ B)
    (contact : A ∩ B ⊆ T.ports) {x y : E}
    (rx : x∈T.rim c) (ry : y∈T.rim c) (xa : x∈A) (yb : y∈B) (nx : x∉T.ports) (ny : y∉T.ports) :
    ∃ i j : T.I, i≠j ∧ (∃ t∈Ioo (0:ℝ) 1,x=T.X.arc i t) ∧ ∃t∈Ioo (0:ℝ) 1,y=T.X.arc j t := by
  obtain ⟨i,ri,t,ht,xt⟩ := on_open_edge T c rx nx
  obtain ⟨j,_,u,hu,yu⟩ := on_open_edge T c ry ny
  refine ⟨i,j,?_,⟨t,ht,xt.symm⟩,u,hu,yu.symm⟩
  rintro rfl
  let Q := T.X.arc i '' Ioo (0:ℝ) 1
  have con : IsConnected Q := (isConnected_Ioo (show (0:ℝ)<1 by norm_num)).image _
    ((T.X.arc_pl i).isPiecewiseAffineOn.continuousOn.mono (fun _ h => ⟨h.1.le,h.2.le⟩))
  have span : Q ⊆ A ∪ B := by
    rintro _ ⟨t,hh,rfl⟩
    exact covers ((T.X.rim c).symm.subset (mem_iUnion.mpr ⟨⟨i,ri⟩,
      (T.X.arc_pl i).bijOn.mapsTo ⟨hh.1.le,hh.2.le⟩⟩))
  obtain ⟨p,⟨w,hw,ew⟩,pa,pb⟩ := isPreconnected_closed_iff.1 con.isPreconnected _ _ ca cb span
    ⟨x,⟨t,ht,xt⟩,xa⟩ ⟨y,⟨u,hu,yu⟩,yb⟩
  exact open_off_ports T i hw (ew.symm ▸ contact ⟨pa,pb⟩)

private theorem ordered_pair {X : Type*} {a b x y : X} (ne : a≠b)
    (eq : ({x,y}:Set X)={a,b}) : (x=a∧y=b) ∨ (x=b∧y=a) := by
  have xa := eq.subset (show x∈({x,y}:Set X) from Or.inl rfl)
  have ya := eq.subset (show y∈({x,y}:Set X) from Or.inr rfl)
  have ab := eq.symm.subset (show a∈({a,b}:Set X) from Or.inl rfl)
  have bb := eq.symm.subset (show b∈({a,b}:Set X) from Or.inr rfl)
  simp only [mem_insert_iff,mem_singleton_iff] at *
  grind

private theorem loc {D U V P : Set Point} (e : RectangleEdit D U V P) (T : MeshPatch E) (c : T.C)
    (q : Point → E) (hq : IsPLHomeomorphOn q D (T.X.disk c))
    (marked : q '' corners D ⊆ T.ports) (fresh : Disjoint (q '' (P ∩ frontier D)) T.ports)
    (A B : Set Point) (ac : IsCompact A) (bc : IsCompact B) (cover : frontier D=A∪B)
    (seams : A∩B⊆corners D) (a b : Point) (ab : a≠b)
    (ends : P∩frontier D={a,b}) (aa : a∈A) (bb : b∈B) :
    ∀ x y : E, {x,y}=q '' (P∩frontier D) → ∃i j:T.I, i≠j ∧
      (∃t∈Ioo (0:ℝ) 1,x=T.X.arc i t) ∧ ∃t∈Ioo (0:ℝ) 1,y=T.X.arc j t := by
  obtain ⟨Dg⟩ := PlanarTargetRectangle.rectangle_data e
  have cp := Dg.parent.isPolyhedron.isClosed
  have af : A⊆frontier D := cover.symm ▸ subset_union_left
  have bf : B⊆frontier D := cover.symm ▸ subset_union_right
  have ad := af.trans cp.frontier_subset
  have bd := bf.trans cp.frontier_subset
  obtain ⟨r,hr⟩ := Dg.parent
  have rim : q '' frontier D=T.rim c := by
    rw [←BingMarkedSquareCharts.planar_chart_rim hr,←image_comp]
    exact (hr.trans hq).image_stdSimplexBoundary_congr (T.X.chart_pl c)
  have cv : T.rim c=q '' A∪q '' B := by rw [←rim,cover,image_union]
  have seam : q '' A∩q '' B⊆T.ports := by
    rw [←hq.bijOn.injOn.image_inter ad bd]
    exact (image_mono seams).trans marked
  have ed : q '' (P∩frontier D)={q a,q b} := by rw [ends,image_pair]
  have qa : q a∈q '' A := mem_image_of_mem q aa
  have qb : q b∈q '' B := mem_image_of_mem q bb
  have neq : q a≠q b := fun eq => ab (hq.bijOn.injOn (ad aa) (bd bb) eq)
  obtain ⟨i,j,ij,one,two⟩ := from_closed_sides T c (q '' A) (q '' B)
    (ac.image_of_continuousOn (hq.isPiecewiseAffineOn.continuousOn.mono ad)).isClosed
    (bc.image_of_continuousOn (hq.isPiecewiseAffineOn.continuousOn.mono bd)).isClosed cv.subset seam
    (cv.symm.subset (Or.inl qa)) (cv.symm.subset (Or.inr qb)) qa qb
    (disjoint_left.mp fresh (ed.symm.subset (Or.inl rfl)))
    (disjoint_left.mp fresh (ed.symm.subset (Or.inr rfl)))
  intro x y he
  rcases ordered_pair neq (he.trans ed) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨i,j,ij,one,two⟩
  · exact ⟨j,i,ij.symm,two,one⟩

/-- Actual rectangle edit as a true target step, using only the current disk
chart, its already marked four corners and freshness of the two seam ends. -/
theorem step {D U V P : Set Point} (e : RectangleEdit D U V P) (T : MeshPatch E) (c : T.C)
    (q : Point → E) (hq : IsPLHomeomorphOn q D (T.X.disk c))
    (marked : q '' corners D ⊆ T.ports) (fresh : Disjoint (q '' (P∩frontier D)) T.ports) :
    Nonempty (Step T c (q '' U) (q '' V) (q '' P)) := by
  apply rectangle_step T c e q hq
  cases e with
  | vertical l a r b t la ar bt =>
    let A := Icc l r ×ˢ ({b}:Set ℝ)
    let B := (({l,r}:Set ℝ) ×ˢ Icc b t) ∪ (Icc l r ×ˢ ({t}:Set ℝ))
    apply loc (RectangleEdit.vertical l a r b t la ar bt) T c q hq marked fresh A B
      (isCompact_Icc.prod isCompact_singleton)
      (((isCompact_singleton.union isCompact_singleton).prod isCompact_Icc).union
        (isCompact_Icc.prod isCompact_singleton)) _ _ (a,b) (a,t)
      (fun eq => bt.ne (congrArg Prod.snd eq)) _
      ⟨⟨la.le,ar.le⟩,rfl⟩ (Or.inr ⟨⟨la.le,ar.le⟩,rfl⟩)
    all_goals rw [show Icc l r ×ˢ Icc b t=rect l r b t from rfl]
    all_goals first | rw [rect_frontier] | skip
    all_goals first | rw [rect_corners (la.trans ar).le bt.le] | skip
    all_goals first | ext ⟨x,y⟩ | rintro ⟨x,y⟩ h
    all_goals simp only [A,B,mem_inter_iff,mem_union,mem_prod,mem_Icc,mem_insert_iff,mem_singleton_iff,mem_setOf_eq,Prod.mk.injEq] at *
    all_goals grind
  | horizontal l r b a t lr ba atp =>
    let A := ({l}:Set ℝ) ×ˢ Icc b t
    let B := (Icc l r ×ˢ ({b,t}:Set ℝ)) ∪ (({r}:Set ℝ) ×ˢ Icc b t)
    apply loc (RectangleEdit.horizontal l r b a t lr ba atp) T c q hq marked fresh A B
      (isCompact_singleton.prod isCompact_Icc)
      ((isCompact_Icc.prod (isCompact_singleton.union isCompact_singleton)).union
        (isCompact_singleton.prod isCompact_Icc)) _ _ (l,a) (r,a)
      (fun eq => lr.ne (congrArg Prod.fst eq)) _
      ⟨rfl,⟨ba.le,atp.le⟩⟩ (Or.inr ⟨rfl,⟨ba.le,atp.le⟩⟩)
    all_goals rw [show Icc l r ×ˢ Icc b t=rect l r b t from rfl]
    all_goals first | rw [rect_frontier] | skip
    all_goals first | rw [rect_corners lr.le (ba.trans atp).le] | skip
    all_goals first | ext ⟨x,y⟩ | rintro ⟨x,y⟩ h
    all_goals simp only [A,B,mem_inter_iff,mem_union,mem_prod,mem_Icc,mem_insert_iff,mem_singleton_iff,mem_setOf_eq,Prod.mk.injEq] at *
    all_goals grind

end RauzyN4.PlanarRectangleWhereEnds
