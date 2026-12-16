import RauzyN4.R148CellBridges

/-! A first actual bridge does not disconnect the region between the nested
cells. The proof uses singleton-overlap obstacle gluing on the original B,
not an assumed annulus chart. A second disjoint bridge can then be built. -/
noncomputable section
open Set Topology
open DifferentialGeometry.Topology
namespace RauzyN4.R148SlitAnnulusBridges
open R148FiniteJordanProtection R148CellBridges R148BoundarySingletonGluing
open R148BoundaryArcNonseparation R148HomologicalPathIntersection R148BoundaryAbsoluteHomology
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

theorem annulus_routing (P D : Cell) (hDP : D.closed ⊆ P.inside)
    (x y : BoundarySpace) (hx : x ∈ annulus P D) (hy : y ∈ annulus P D) :
    JoinedIn (annulus P D) x y := by
  letI := boundarySpace_locallyPathConnectedSpace
  have cover (z : BoundarySpace) : z ∈ P.inside ∨ z ∈ D.outside := by
    by_cases hz : z ∈ D.closed
    · exact Or.inl (hDP hz)
    · apply Or.inr
      rw [←closed_compl D]
      exact hz
  have hH : Subsingleton (integralSingularHomology 1 BoundarySpace) :=
    ModuleCat.subsingleton_of_isZero (boundaryIntegerH1IsZero.of_iso (integerCoefficientIso 1 BoundarySpace))
  exact joinedIn_inter_of_H1_zero P.inside D.outside P.inside_open D.outside_open cover hH
    hx.1 hy.1 hx.2 hy.2 (P.inside_pathConnected.joinedIn x hx.1 y hy.1)
      (D.outside_pathConnected.joinedIn x hx.2 y hy.2)

/-- Even the complete original bridge is avoided. -/
theorem slit_routing (P D : Cell) (hDP : D.closed ⊆ P.inside) (T : Bridge P D)
    (x y : BoundarySpace) (hx : x ∈ annulus P D \ range T.path)
    (hy : y ∈ annulus P D \ range T.path) :
    JoinedIn (annulus P D \ range T.path) x y := by
  let F := P.insideᶜ
  let E := range T.path
  have hF : IsClosed F := P.inside_open.isClosed_compl
  have hE : IsClosed E := (isCompact_range T.path.continuous).isClosed
  have haF : T.a ∈ F := fun h => disjoint_left.mp (circle_not_inside P) T.a_circle h
  have haE : T.a ∈ E := ⟨0,T.path.source⟩
  have hbE : T.b ∈ E := ⟨1,T.path.target⟩
  have hbD : T.b ∈ D.closed := circle_subset_closed D T.b_circle
  have hFE : F ∩ E ⊆ {T.a} := by
    rw [inter_comm]
    exact T.outer_meet.subset
  have hpathF : JoinedIn Fᶜ x y := by
    change JoinedIn (P.insideᶜ)ᶜ x y
    rw [compl_compl]
    exact P.inside_pathConnected.joinedIn x hx.1.1 y hy.1.1
  have hpathE : JoinedIn Eᶜ x y := embedded_arc_avoiding_paths T.path T.embedded x y hx.2 hy.2
  have hpathFE := joinedIn_compl_union F E hF hE T.a haF haE hFE hpathF hpathE
  have hFED : (F ∪ E) ∩ D.closed ⊆ {T.b} := by
    rintro z ⟨hz|hz,hd⟩
    · exact False.elim (hz (hDP hd))
    · exact T.inner_meet.subset ⟨hz,hd⟩
  have hpathD : JoinedIn D.closedᶜ x y := by
    rw [closed_compl]
    exact D.outside_pathConnected.joinedIn x hx.1.2 y hy.1.2
  have hall := joinedIn_compl_union (F ∪ E) D.closed (hF.union hE) D.closed_isClosed
    T.b (Or.inr hbE) hbD hFED hpathFE hpathD
  apply hall.mono
  intro z hz
  refine ⟨⟨?_,?_⟩,fun he => hz (Or.inl (Or.inr he))⟩
  · by_contra h
    exact hz (Or.inl (Or.inl h))
  · rw [←closed_compl D]
    exact fun hd => hz (Or.inr hd)

theorem exists_circle_point_ne (P : Cell) (a : BoundarySpace) :
    ∃ x ∈ range P.circle, x ≠ a := by
  obtain ⟨A,D,x,y,hxy,_,_,hcov,hmeet,_,_⟩ :=
    R148CircleTwoArcCover.exists_two_proper_compact_arcs P.circle P.embedded.injective
  have hends : ({x,y} : Set BoundarySpace) ⊆ range P.circle :=
    hmeet.symm.subset.trans (inter_subset_left.trans (subset_union_left.trans hcov.subset))
  by_cases hx : x = a
  · exact ⟨y,hends (Or.inr rfl),fun hy => hxy (hx.trans hy.symm)⟩
  · exact ⟨x,hends (Or.inl rfl),hx⟩

/-- Two disjoint actual bridges between the same two circles, avoiding a
specified off-circle point. Distinctness holds on both boundary circles. -/
theorem exists_two_bridges (P D : Cell) (hDP : D.closed ⊆ P.inside)
    (z : BoundarySpace) (hzP : z ∈ P.inside) (hzD : z ∉ D.closed) :
    ∃ T S : Bridge P D, Disjoint (range T.path) (range S.path) ∧
      z ∉ range T.path ∧ z ∉ range S.path ∧ T.a ≠ S.a ∧ T.b ≠ S.b := by
  have hzPC : z ∉ range P.circle := P.sides_cover.subset (Or.inl hzP)
  have hzDC : z ∉ range D.circle := fun h => hzD (circle_subset_closed D h)
  obtain ⟨x,hx,_⟩ := exists_circle_point_ne P z
  obtain ⟨y,hy,_⟩ := exists_circle_point_ne D z
  let G : Finset BoundarySpace := {z}
  have avoid (Q : Cell) (w : BoundarySpace) (hw : w ∈ range Q.circle)
      (hz : z ∉ range Q.circle) : w ∉ (G : Set BoundarySpace) := by
    simpa only [G,Finset.coe_singleton,mem_singleton_iff] using
      (show w ≠ z from fun he => hz (he ▸ hw))
  obtain ⟨T,hT⟩ := bridge_avoiding P D hDP ∅ isClosed_empty
    (by intro a b ha hb; simpa only [sdiff_empty] using annulus_routing P D hDP a b ha.1 hb.1)
    G x y hx hy (by simpa using avoid P x hx hzPC) (by simpa using avoid D y hy hzDC)
  have hzT : z ∉ range T.path := fun h => disjoint_left.mp hT h (by simp [G])
  obtain ⟨x',hx',hx'a⟩ := exists_circle_point_ne P T.a
  obtain ⟨y',hy',hy'b⟩ := exists_circle_point_ne D T.b
  have hx'T : x' ∉ range T.path := fun h => hx'a (T.outer_meet.subset
    ⟨h,fun hi => disjoint_left.mp (circle_not_inside P) hx' hi⟩)
  have hy'T : y' ∉ range T.path := fun h => hy'b (T.inner_meet.subset
    ⟨h,circle_subset_closed D hy'⟩)
  obtain ⟨S,hS⟩ := bridge_avoiding P D hDP (range T.path)
    (isCompact_range T.path.continuous).isClosed (slit_routing P D hDP T)
    G x' y' hx' hy' (fun h => h.elim hx'T (avoid P x' hx' hzPC))
      (fun h => h.elim hy'T (avoid D y' hy' hzDC))
  have hdis : Disjoint (range T.path) (range S.path) := disjoint_left.mpr
    (fun w ht hs => disjoint_left.mp hS hs (Or.inl ht))
  exact ⟨T,S,hdis,hzT,fun h => disjoint_left.mp hS h (by simp [G]),
    fun he => disjoint_left.mp hdis ⟨0,T.path.source⟩ ⟨0,S.path.source.trans he.symm⟩,
    fun he => disjoint_left.mp hdis ⟨1,T.path.target⟩ ⟨1,S.path.target.trans he.symm⟩⟩

end RauzyN4.R148SlitAnnulusBridges
