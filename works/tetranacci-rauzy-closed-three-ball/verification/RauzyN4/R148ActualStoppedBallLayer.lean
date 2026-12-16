import RauzyN4.R148ActualFirstStops
import RauzyN4.R148AmbientCellAttachment
import RauzyN4.BingFrameGeometryFromIntrinsicCells

/-! The mixed first-stop three-balls have a genuine common lower layer
in the root. No triangulation in the current parameter coordinates is
required to construct all radial extensions for this layer. -/

noncomputable section
open Set Topology Metric
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.R148ActualStoppedBallLayer

open R148AdaptiveBlockCoordinates R148AdaptiveFiniteGeometry R148AdaptiveFrozenSequence
open R148AdaptiveCanonicalTransport R148AmbientMacroStages R148AmbientMacroCover
open R148ActualMarkedStopping R148ActualStoppedHierarchy R148ActualFirstStops
open R148LiteralMacroVertexOracle R148LiteralPhysicalStageTerminal R148SteppedSurfaceProjection
open R148AmbientCellAttachment BingPhysicalColouredTileTransport R148ActualSphereCompactification
open BingLiteralPLFrameRealization R148ColourThreeSourceChart

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

def lower {S : State} (c : Stops S) : Set Source := ⋃ i, (Subtype.val : c.cell i → Source) '' c.wall i

theorem mem_lower_iff {S : State} (c : Stops S) (i : Fin c.count) (z : c.cell i) :
    z.val ∈ lower c ↔ z ∈ c.wall i := by
  constructor
  · intro hz
    obtain ⟨j,⟨v,hv,eq⟩⟩ := mem_iUnion.mp hz
    by_cases same : i=j
    · subst j
      exact (Subtype.ext eq : v=z) ▸ hv
    · exact c.meet i j same z.val z.property (eq ▸ v.property)
  · intro h
    exact mem_iUnion.mpr ⟨i,z,h,rfl⟩

theorem root_in_lower {S : State} (c : Stops S) : rim ⊆ lower c := by
  intro z hz
  obtain ⟨i,hi⟩ := iUnion_eq_univ_iff.mp c.cover z
  exact (mem_lower_iff c i ⟨z,hi⟩).mpr (c.trace_in i hz)

private theorem pl_pair {D : Set E3} (ball : IsPLBall 3 D) :
    ∃ e : Ball V3 ≃ₜ D, ∀ p : Ball V3, (e p).val ∈ frontier D ↔ p.val ∈ Rim V3 := by
  obtain ⟨q,hq⟩ := ball
  let b : stdSimplex ℝ (Fin 4) ≃ₜ Ball V3 := DifferentialGeometry.Simplex.stdSimplexNormedBallHomeomorph
    (ContinuousLinearEquiv.refl ℝ V3)
  let e := b.symm.trans hq.homeomorph
  have rimQ := IsPLHomeomorphOn.image_stdSimplexBoundary (n := 2) hq
  have on (x : stdSimplex ℝ (Fin 4)) : q x.val ∈ frontier D ↔ x.val ∈ stdSimplexBoundary 3 := by
    rw [← rimQ]
    constructor
    · rintro ⟨y,hy,eq⟩
      exact hq.bijOn.injOn hy.1 x.property eq ▸ hy
    · intro hx
      exact ⟨x.val,hx,rfl⟩
  have sphere (x : stdSimplex ℝ (Fin 4)) : x.val ∈ stdSimplexBoundary 3 ↔ (b x).val ∈ Rim V3 := by
    have h := DifferentialGeometry.Simplex.stdSimplexNormedBallHomeomorph_mem_sphere_iff
      (ContinuousLinearEquiv.refl ℝ V3) x
    exact ⟨fun hx => h.mpr hx.2,fun hx => ⟨x.property,h.mp hx⟩⟩
  refine ⟨e,fun p => ?_⟩
  change q (b.symm p).val ∈ frontier D ↔ _
  rw [on,sphere,b.apply_symm_apply]

theorem first_stop_charts {g : Ambient} (hg : Advances g) (cells : IndividualCells 3) (d : ℕ)
    (c : Stops (canonical g d)) (u : Fin c.count ≃ ↥(cut colourThree.val d))
    (occ : ∀ i, c.cell i = (Subtype.val : Source → E3) ⁻¹' stopCell g 0 d (u i).val ∧
      c.wall i = {z : c.cell i | z.val.val ∈ frontier (stopCell g 0 d (u i).val)}) :
    (∀ i, IsClosed (c.wall i)) ∧ ∀ i, ∃ e : Ball V3 ≃ₜ c.cell i,
      ∀ x : Ball V3, e x ∈ c.wall i ↔ x.val ∈ Rim V3 := by
  refine ⟨fun i => ?_,fun i => ?_⟩
  · rw [(occ i).2]
    exact isClosed_frontier.preimage (continuous_subtype_val.comp continuous_subtype_val)
  · let v := u i
    let t := v.val.2
    let D := stopCell g 0 d v.val
    let p := (level g (0+(d+v.val.1))).trans planeEuclideanHomeomorph
    have C : p '' D = physicalBody 3 t := by
      calc
        _ = planeEuclideanHomeomorph '' ((level g (0+(d+v.val.1))) '' ((level g (0+(d+v.val.1))) ⁻¹' body 3 t)) :=
          (Set.image_image _ _ _).symm
        _ = _ := by rw [(level g _).surjective.image_preimage,planeEuclideanHomeomorph.image_eq_preimage_symm] <;> rfl
    have old := (mem_cut_iff colourThree.val d v.val.1 t).mp v.property
    have valid := descendant_valid colourThree.property ((mem_tiles_iff _ _ _).mp old.2.2.1)
    obtain ⟨q,qR⟩ := pl_pair (C.symm ▸ physical_ball cells t valid)
    have cover := (first_cell g).symm.trans (stops_cover hg 0 d colourThree.val colourThree.property)
    have sub : D ⊆ sourceSolid := fun x hx => cover.symm.subset (mem_iUnion.mpr ⟨v,hx⟩)
    let a : (p '' D) ≃ₜ c.cell i := (R148ActualFirstStops.lifted sub p).trans (Homeomorph.setCongr (occ i).1.symm)
    refine ⟨q.trans a,fun x => ?_⟩
    rw [(occ i).2]
    change p.symm (q x).val ∈ frontier D ↔ x.val ∈ Rim V3
    rw [← qR]
    change (q x).val ∈ p.symm ⁻¹' frontier D ↔ (q x).val ∈ frontier (p '' D)
    rw [← p.image_eq_preimage_symm,p.image_frontier]

private def rimChart {S : State} (c : Stops S) (i : Fin c.count) (e : Ball V3 ≃ₜ c.cell i)
    (rimEq : ∀ x : Ball V3, e x ∈ c.wall i ↔ x.val ∈ Rim V3) :
    Rim V3 ≃ₜ {z : lower c // z.val ∈ c.cell i} where
  toFun x := ⟨⟨(e (includeRim x)).val,(mem_lower_iff c i _).mpr ((rimEq _).mpr x.property)⟩,(e _).property⟩
  invFun y := by
    let v : c.cell i := ⟨y.val.val,y.property⟩
    have hw : v ∈ c.wall i := (mem_lower_iff c i v).mp y.val.property
    exact ⟨(e.symm v).val,(rimEq _).mp (by rwa [e.apply_symm_apply])⟩
  left_inv x := by
    apply Subtype.ext
    change (e.symm (e (includeRim x))).val = x.val
    exact congrArg (fun z : Ball V3 => z.val) (e.symm_apply_apply (includeRim x))
  right_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    change (e (e.symm (⟨y.val.val,y.property⟩ : c.cell i))).val = y.val.val
    exact congrArg (fun z : c.cell i => z.val)
      (e.apply_symm_apply (⟨y.val.val,y.property⟩ : c.cell i))
  continuous_toFun := (((continuous_subtype_val.comp (e.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _).subtype_mk _)
  continuous_invFun := (continuous_subtype_val.comp (e.symm.continuous.comp
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))).subtype_mk _

theorem extend_inside {S : State} (c : Stops S) (walls : ∀ i, IsClosed (c.wall i))
    (charts : ∀ i, ∃ e : Ball V3 ≃ₜ c.cell i, ∀ x : Ball V3, e x ∈ c.wall i ↔ x.val ∈ Rim V3)
    (u : ↥(lower c) ≃ₜ ↥(lower c)) (keep : ∀ i (x : lower c), x.val ∈ c.cell i ↔ (u x).val ∈ c.cell i) :
    ∃ G : Source ≃ₜ Source, (∀ x : lower c, G x.val = (u x).val) ∧ ∀ i, G '' c.cell i = c.cell i := by
  classical
  choose e r using charts
  let A : Layer Source (Fin c.count) V3 := {
    lower := lower c, cell := c.cell,
    lowerClosed := isClosed_iUnion_of_finite (fun i => (c.closed i).isClosedMap_subtype_val _ (walls i)),
    cellClosed := c.closed, locallyFinite := locallyFinite_of_finite _,
    covers := fun x => Or.inr (iUnion_eq_univ_iff.mp c.cover x),
    meet := fun i j ne x hx => (mem_lower_iff c i ⟨x,hx.1⟩).mpr (c.meet i j ne x hx.1 hx.2),
    chart := e,rim := fun i => rimChart c i (e i) (r i),chart_rim := fun _ _ => by
      simp only [rimChart,Homeomorph.homeomorph_mk_coe,Equiv.coe_fn_mk] }
  obtain ⟨G,h,ks,_⟩ := extendLayer A A u keep ∅ (fun _ hf => hf.elim) (fun _ hf => hf.elim)
  exact ⟨G,h,ks⟩

end RauzyN4.R148ActualStoppedBallLayer
