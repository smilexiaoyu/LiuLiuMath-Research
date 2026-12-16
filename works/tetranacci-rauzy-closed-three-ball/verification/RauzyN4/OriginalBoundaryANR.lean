import RauzyN4.BoundaryNeighborhoodRefinement
import RauzyN4.ClosedCarrierSkeletonExtension

/-! Unconditional metric ANR of the ENTIRE unchanged original boundary.
The original twelve closed roots and all their full nonempty intersections
are proved absolute extensors. Score extension constructs a compatible
closed cover on an OPEN source neighborhood. The already proved descending
overlap extension and finite pasting then extend the prescribed boundary map.
No disk, sphere, collapse, local homology or boundary-ANR assumption is used. -/
noncomputable section
open Set Topology
namespace RauzyN4.BoundaryANR
universe u
set_option maxHeartbeats 6000000

theorem boundaryFace_tietze (r : Fin 12) : TietzeExtension.{u,0} (boundaryFace r) := by
  letI := OriginalExtensor.original_roots_tietze r
  exact ExtensorModels.homeomorph_transfer (rootBoundaryFaceHomeomorph r).symm

/-- Every continuous map from a closed subset of ANY metric source extends
to an actual open neighborhood, with every original value unchanged. -/
theorem original_boundary_metricANE : ANR.MetricANE.{0,u} BoundarySpace := by
  intro Y _ A hA f
  obtain ⟨R⟩ := BoundaryNeighborhood.exists_neighborhood_refinement A hA f
  let AU : Set R.U := Subtype.val ⁻¹' A
  have hAU : IsClosed AU := hA.preimage continuous_subtype_val
  let fU : C(AU,BoundarySpace) := {
    toFun x := f ⟨x.val.val,x.property⟩
    continuous_toFun := f.continuous.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _) }
  have hfU : ClosedCarrier.Compatible R.piece boundaryFace AU fU := by
    intro a r ha
    exact (R.trace ⟨a.val.val,a.property⟩ r).mp ha
  have proper : ∀ s : Finset (Fin 12), 2 ≤ s.card →
      (ClosedCarrier.joint boundaryFace s).Nonempty →
        TietzeExtension.{u,0} (ClosedCarrier.joint boundaryFace s) := by
    intro s hs hpos
    exact BoundaryRootIntersections.boundaryJoint_tietze
      (Finset.card_pos.mp (by omega)) hpos
  obtain ⟨E,hE⟩ := ClosedCarrier.extend_overlap_skeleton R.piece boundaryFace R.closed
    R.positive proper AU hAU fU hfU
  have pieces : ∀ r, ∃ q : C(R.piece r,boundaryFace r),
      ∀ (x : R.piece r) (hx : x.val ∈ E.domain),
        (q x).val = E.map ⟨x.val,hx⟩ := by
    intro r
    let B : Set (R.piece r) := Subtype.val ⁻¹' E.domain
    let b : C(B,boundaryFace r) := {
      toFun x := ⟨E.map ⟨x.val.val,x.property⟩,
        E.compatible ⟨x.val.val,x.property⟩ r x.val.property⟩
      continuous_toFun := (E.map.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)).subtype_mk _ }
    letI := boundaryFace_tietze r
    obtain ⟨q,hq⟩ := b.exists_restrict_eq (E.closed.preimage continuous_subtype_val)
    refine ⟨q,?_⟩
    intro x hx
    exact congrArg (fun k : C(B,boundaryFace r) => (k ⟨x,hx⟩).val) hq
  choose q hq using pieces
  let maps : ∀ r, C(R.piece r,BoundarySpace) := fun r =>
    ⟨fun x => (q r x).val, continuous_subtype_val.comp (q r).continuous⟩
  have agree : ∀ r s x (hr : x ∈ R.piece r) (hs : x ∈ R.piece s),
      maps r ⟨x,hr⟩ = maps s ⟨x,hs⟩ := by
    intro r s x hr hs
    by_cases hrs : r = s
    · subst s; rfl
    · have hcard : 2 ≤ ({r,s} : Finset (Fin 12)).card := by simp [hrs]
      have hxE : x ∈ E.domain := hE {r,s} hcard (by
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact hr
        · simpa only [Finset.mem_singleton.mp hk] using hs)
      exact (hq r ⟨x,hr⟩ hxE).trans (hq s ⟨x,hs⟩ hxE).symm
  let G := ClosedPasting.paste R.piece R.closed R.covers maps agree
  refine ⟨R.U,R.isOpen,R.contains,G,?_⟩
  intro a
  let aU : R.U := ⟨a.val,R.contains a.property⟩
  have hx : aU ∈ ⋃ r, R.piece r := by rw [R.covers]; trivial
  obtain ⟨r,hr⟩ := mem_iUnion.mp hx
  have hg := ClosedPasting.paste_on R.piece R.closed R.covers maps agree r ⟨aU,hr⟩
  exact hg.trans ((hq r ⟨aU,hr⟩ (E.contains a.property)).trans
    (E.agrees ⟨aU,a.property⟩))

/-- Universal metric ANR of the actual full relative frontier, in every
fixed ambient universe. This is distinct from a homotopy sphere or 3-ball. -/
theorem original_boundary_ANR : ANR.MetricANR.{0,u} BoundarySpace :=
  ANR.metricANE_implies_ANR original_boundary_metricANE

theorem original_boundary_neighborhood_retraction
    {Y : Type u} [MetricSpace Y]
    (e : C(BoundarySpace,Y)) (he : Topology.IsClosedEmbedding e) :
    ANR.NeighborhoodRetraction e := original_boundary_ANR Y inferInstance e he

end RauzyN4.BoundaryANR
