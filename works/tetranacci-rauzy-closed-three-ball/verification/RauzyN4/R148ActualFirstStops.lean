import RauzyN4.R148ActualStoppedHierarchy
import RauzyN4.BingLiteralPLFrameRealization

/-! First stops are built from the actual marked addresses. An ordinary
ambient chart transports the individual PL model, including both marked
subsets, into the two nested source subtypes used by the cap theorem. -/

noncomputable section
open Set Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.R148ActualFirstStops

open R148AmbientMacroCover R148AmbientMacroStages R148MacroTilingFrontier R148GlobalFacetParents
open R148LiteralMacroVertexOracle R148ActualMarkedStopping R148ActualRegisteredBodyTrace
open R148ActualStoppedHierarchy R148AdaptiveBlockCoordinates R148AdaptiveCanonicalTransport
open R148AdaptiveFrozenSequence R148PhysicalAmbientModelCells R148LiteralPhysicalStageTerminal
open R148ColourThreeSourceChart R148SteppedSurfaceProjection BingPhysicalColouredTileTransport
open R148AdaptiveFiniteGeometry R148LiteralFrameRealization BingLiteralPLFrameRealization
open R148ActualSphereCompactification R148NormalizedMacroLimit BingStoppedCellProtection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

private theorem body_nonempty (s : RootAddr) (vs : ValidFacet s.1 s.2) : (body 3 s).Nonempty := by
  obtain ⟨_,⟨_,⟨x,hx,_⟩,_⟩⟩ := normalized_nonempty s 3
  exact ⟨⟨P x,total_P _⟩,(mem_body_iff _ _ _).mpr ⟨vs,x,hx,rfl⟩⟩

theorem physical_ball (cells : IndividualCells 3) (s : RootAddr) (vs : ValidFacet s.1 s.2) :
    IsPLBall 3 (physicalBody 3 s) := by
  obtain ⟨z,hz⟩ := body_nonempty s vs
  have nonempty : (exclusive 3 s).Nonempty := by
    by_contra h
    have hc := dense_exclusive 3 s hz
    simpa only [Set.not_nonempty_iff_eq_empty.mp h,closure_empty,Set.mem_empty_iff_false] using hc
  obtain ⟨x,hx⟩ := nonempty
  have nx : name 3 x = {s} := by
    ext t
    exact ⟨fun ht => Set.mem_singleton_iff.mpr (hx.2 t ht),fun ht => (Set.mem_singleton_iff.mp ht).symm ▸ hx.1⟩
  let i : Row 3 := ⟨{s},⟨x,nx⟩,by simp [rank]⟩
  have hs : physicalCommon 3 i.val = physicalBody 3 s := by
    ext y
    exact Set.singleton_subset_iff
  obtain ⟨q,hq,_⟩ := chart_of_euclidean_cell (cells 3 (by decide) i)
  exact ⟨q,hs ▸ hq⟩

def lifted {B D : Set E3} (sub : D ⊆ B) (p : E3 ≃ₜ E3) :
    (p '' D) ≃ₜ {x : B // x.val ∈ D} where
  toFun z := by
    have h : p.symm z.val ∈ D := by
      obtain ⟨w,hw,ew⟩ := z.property
      rwa [← ew,p.symm_apply_apply]
    exact ⟨⟨p.symm z.val,sub h⟩,h⟩
  invFun z := ⟨p z.val.val,⟨z.val.val,z.property,rfl⟩⟩
  left_inv z := Subtype.ext (p.apply_symm_apply _)
  right_inv z := Subtype.ext (Subtype.ext (p.symm_apply_apply _))
  continuous_toFun := (((p.symm.continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _)
  continuous_invFun := (p.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

private theorem lift_set {B D A : Set E3} (sub : D ⊆ B) (p : E3 ≃ₜ E3) :
    lifted sub p '' ((Subtype.val : p '' D → E3) ⁻¹' (p '' A)) =
      {z : {x : B // x.val ∈ D} | z.val.val ∈ A} := by
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨x,hx,ex⟩ := hy
    change p.symm y.val ∈ A
    rwa [← ex,p.symm_apply_apply]
  · intro hz
    exact ⟨(lifted sub p).symm z,⟨z.val.val,hz,rfl⟩,(lifted sub p).apply_symm_apply z⟩

private theorem nested_chart {B D : Set E3} (sub : D ⊆ B) (p : E3 ≃ₜ E3)
    (pl : IsPLBall 3 (p '' D)) (tr : IsConnected (D ∩ frontier B))
    (comp : IsConnected (frontier D \ (D ∩ frontier B))) :
    Nonempty (TraceChart {x : B // x.val ∈ D}
      {z | z.val.val ∈ frontier D} {z | z.val.val ∈ frontier B}) := by
  let A := D ∩ frontier B
  have dc : IsCompact D := by
    simpa only [Set.image_image,p.symm_apply_apply,Set.image_id'] using
      pl.isPolyhedron.isCompact.image p.symm.continuous
  have ca : IsCompact A := dc.of_isClosed_subset (dc.isClosed.inter isClosed_frontier) inter_subset_left
  have inWall : A ⊆ frontier D := fun x hx => (mem_frontier_iff_notMem_interior hx.1).mpr
    (fun hd => hx.2.2 ((interior_mono sub) hd))
  have imageDiff : p '' (frontier D \ A) = p '' frontier D \ p '' A := by
    ext y
    constructor
    · rintro ⟨x,⟨hi,no⟩,rfl⟩
      exact ⟨⟨x,hi,rfl⟩,fun h => no (p.injective.mem_set_image.mp h)⟩
    · rintro ⟨⟨x,hi,rfl⟩,no⟩
      exact ⟨x,⟨hi,fun h => no ⟨x,h,rfl⟩⟩,rfl⟩
  refine ⟨⟨p '' D,pl,p '' A,lifted sub p,ca.image p.continuous,tr.image _ p.continuous.continuousOn,
    (Set.image_mono inWall).trans (p.image_frontier _).subset,?_,?_,?_⟩⟩
  · rw [← p.image_frontier,← imageDiff]
    exact comp.image _ p.continuous.continuousOn
  · rw [← p.image_frontier]
    exact lift_set sub p
  · rw [lift_set sub p]
    ext z
    exact ⟨fun h => h.2,fun h => ⟨z.property,h⟩⟩

theorem exists_first_stops {g : Ambient} (hg : Advances g) (cells : IndividualCells 3) (d : ℕ) :
    ∃ c : Stops (canonical g d), ∃ e : Fin c.count ≃ ↥(cut colourThree.val d),
      ∀ i, c.cell i = (Subtype.val : Source → E3) ⁻¹' stopCell g 0 d (e i).val ∧
        c.wall i = {z : c.cell i | z.val.val ∈ frontier (stopCell g 0 d (e i).val)} := by
  classical
  let I := ↥(cut colourThree.val d)
  let u := (Fintype.equivFin I).symm
  let D (i : Fin (Fintype.card I)) := stopCell g 0 d (u i).val
  let C (i : Fin (Fintype.card I)) : Set Source := Subtype.val ⁻¹' D i
  let W (i : Fin (Fintype.card I)) : Set (C i) := {z | z.val.val ∈ frontier (D i)}
  have cover := (first_cell g).symm.trans (stops_cover hg 0 d colourThree.val colourThree.property)
  have sub (i : Fin (Fintype.card I)) : D i ⊆ sourceSolid :=
    fun x hx => cover.symm.subset (mem_iUnion.mpr ⟨u i,hx⟩)
  have hC : ⋃ i, C i = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨v,hv⟩ := mem_iUnion.mp (cover.subset x.property)
    exact ⟨u.symm v,by change x.val ∈ stopCell g 0 d (u (u.symm v)).val; rwa [u.apply_symm_apply]⟩
  have trace (i : Fin (Fintype.card I)) : (Subtype.val : C i → Source) ⁻¹' rim ⊆ W i := by
    intro x hx
    change x.val.val ∈ frontier sourceSolid at hx
    change x.val.val ∈ frontier (D i)
    exact (mem_frontier_iff_notMem_interior (show x.val.val ∈ D i from x.property)).mpr
      (fun hi => hx.2 ((interior_mono (sub i)) hi))
  have charts (i : Fin (Fintype.card I)) : (Subtype.val : C i → Source) ⁻¹' rim = ∅ ∨
      Nonempty (TraceChart (C i) (W i) ((Subtype.val : C i → Source) ⁻¹' rim)) := by
    let v := u i
    have dat := (mem_cut_iff colourThree.val d v.val.1 v.val.2).mp v.property
    have goodness := actual_good_trace hg 0 (d+v.val.1) colourThree.val v.val.2 colourThree.property dat.2.2.2.1
    rw [first_cell] at goodness
    change D i ∩ frontier sourceSolid = ∅ ∨ (IsPathConnected (D i ∩ frontier sourceSolid) ∧
      IsPathConnected (frontier (D i) \ (D i ∩ frontier sourceSolid))) at goodness
    rcases goodness with empty | ⟨tr,comp⟩
    · left
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact (Set.eq_empty_iff_forall_notMem.mp empty) x.val.val ⟨x.property,hx⟩
    · right
      let p := (level g (0+(d+v.val.1))).trans planeEuclideanHomeomorph
      have phys : p '' D i = physicalBody 3 v.val.2 := by
        calc
          _ = planeEuclideanHomeomorph '' (level g (0+(d+v.val.1)) '' (level g (0+(d+v.val.1)) ⁻¹' body 3 v.val.2)) :=
            (Set.image_image _ _ _).symm
          _ = _ := by rw [(level g _).surjective.image_preimage,planeEuclideanHomeomorph.image_eq_preimage_symm]; rfl
      have valid := descendant_valid colourThree.property ((mem_tiles_iff _ _ _).mp dat.2.2.1)
      exact nested_chart (sub i) p (phys.symm ▸ physical_ball cells v.val.2 valid)
        tr.isConnected comp.isConnected
  have old (s : ValidAddress) (markS : s.val ∈ R148AdaptiveRootPartition.mark (canonical g d)) :
      ∃ J : Set (Fin (Fintype.card I)), (Subtype.val : Source → E3) ⁻¹' (canonical g d).cell s = ⋃ i ∈ J, C i := by
    have own : ancestor s.val d = colourThree.val := markS
    have hs : s.val ∈ tiles colourThree.val d := own ▸ ((mem_tiles_iff _ _ _).mpr (ancestor_reaches s.val s.property d))
    have old := stopped_parent_union hg 0 d colourThree.val colourThree.property s.val hs
    rw [Nat.zero_add] at old
    refine ⟨{i | ancestor (u i).val.2 (u i).val.1=s.val},?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨v,hv⟩ := mem_iUnion.mp (old.subset hx)
      obtain ⟨q,xc⟩ := mem_iUnion.mp hv
      refine mem_iUnion₂.mpr ⟨u.symm v,?_,?_⟩
      · change ancestor (u (u.symm v)).val.2 (u (u.symm v)).val.1=s.val
        rwa [u.apply_symm_apply]
      · change x.val ∈ stopCell g 0 d (u (u.symm v)).val
        rwa [u.apply_symm_apply]
    · intro hx
      obtain ⟨i,hi,xi⟩ := mem_iUnion₂.mp hx
      exact old.symm.subset (mem_iUnion.mpr ⟨u i,mem_iUnion.mpr ⟨hi,xi⟩⟩)
  let c : Stops (canonical g d) := {
    count := Fintype.card I, cell := C, closed := fun i => (cell_closed _ _ _).preimage continuous_subtype_val,
    cover := hC, wall := W, meet := fun i j ne x hi hj =>
      distinct_stops_meet_frontier hg 0 d colourThree.val colourThree.property (u i) (u j)
        (fun eq => ne (u.injective eq)) ⟨hi,hj⟩,
    trace_in := trace, trace_chart := charts, old_union := old }
  exact ⟨c,u,fun _ => ⟨rfl,rfl⟩⟩

end RauzyN4.R148ActualFirstStops
