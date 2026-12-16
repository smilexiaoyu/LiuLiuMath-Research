import RauzyN4.R148AdaptiveFiniteGeometry

/-! The two stopping operations and the finite planar drawing give a
single compatible ambient block and protect a whole cell at every point
of the requested compact. -/

noncomputable section
open Set Topology Metric

namespace RauzyN4.R148AdaptiveProtectedBlock

open R148AmbientMacroCover R148AmbientMacroStages R148AdaptiveBlockCoordinates
open R148AdaptiveFrozenSequence R148AdaptiveRootPartition R148AdaptivePlanarRead
open R148AdaptiveFiniteGeometry R148PhysicalAmbientModelCells R148GlobalFacetParents
open R148LiteralPhysicalStageTerminal R148ColourThreeSourceChart
open BingPhysicalColouredTileTransport BingStoppedCellProtection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

private theorem ambient_holds (S : State) (root : Root S) (c : Stops S)
    (G : Source ≃ₜ Source) (unions : ∀ I : Set (Fin c.count), G '' (⋃ i ∈ I, c.cell i) = ⋃ i ∈ I, c.cell i)
    (q : E3 ≃ₜ E3) (eq : ∀ z : Source, q z.val = (G z).val) (outside : EqOn q id (interior sourceSolid)ᶜ) :
    Holds S q := by
  intro s
  by_cases markS : s.val ∈ mark S
  · obtain ⟨I,u⟩ := c.old_union s markS
    have keep : G '' ((Subtype.val : Source → E3) ⁻¹' S.cell s) = Subtype.val ⁻¹' S.cell s := by
      rw [u,unions I]
    have inB := marked_inside S root markS
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      let z : Source := ⟨x,inB hx⟩
      change q z.val ∈ S.cell s
      rw [eq]
      exact keep.subset ⟨z,hx,rfl⟩
    · intro hy
      let z : Source := ⟨y,inB hy⟩
      obtain ⟨w,hw,ew⟩ := keep.symm.subset (show z ∈ Subtype.val ⁻¹' S.cell s from hy)
      exact ⟨w.val,hw,(eq w).trans (congrArg Subtype.val ew)⟩
  · have same : EqOn q id (S.cell s) := by
      intro x hx
      apply outside
      intro interior
      exact (outside_contact S root s markS hx (interior_subset interior)).2 interior
    calc
      q '' S.cell s = id '' S.cell s := same.image_eq
      _ = _ := Set.image_id _

private theorem holds_comp {S : State} {p q : E3 ≃ₜ E3} (hp : Holds S p) (hq : Holds S q) :
    Holds S (p.trans q) := by
  intro s
  calc
    _ = q '' (p '' S.cell s) := (Set.image_image _ _ _).symm
    _ = _ := by rw [hp s,hq s]

theorem block {g : Ambient} (hg : Advances g) (S : State) (root : Root S)
    (spec : Geometry g S) (K : Set E3) (compact : IsCompact K) (inside : K ⊆ interior sourceSolid)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ b : Step S, Faces (next g S b) ε ∧ Safe (next g S b) K := by
  classical
  let c := spec.stops
  let p := spec.reference
  let Kroot : Set Source := Subtype.val ⁻¹' K
  have cK : IsCompact Kroot := source_compact.isClosed.isClosedEmbedding_subtypeVal.isCompact_preimage compact
  have cr : IsCompact rim := source_compact.isClosed.isClosedEmbedding_subtypeVal.isCompact_preimage
    (source_compact.of_isClosed_subset isClosed_frontier
      (frontier_subset_closure.trans source_compact.isClosed.closure_eq.subset))
  have sep : Disjoint rim Kroot := disjoint_left.mpr (fun _ hr hk => hr.2 (inside hk))
  obtain ⟨_,δ,hδ,_,cap⟩ := exists_stopped_cell_protection c.cell c.closed c.cover c.wall c.meet
    rim Kroot cr cK sep c.trace_in c.trace_chart 82
  obtain ⟨h,N,hh,labels,small⟩ := draw p (lt_min hδ pos)
  obtain ⟨e⟩ := spec.extend h hh labels
  obtain ⟨d⟩ := spec.tables N
  let W (i : Fin c.count) (w : Fin (d.a i)) := e.localMap i '' d.W i w
  let V (i : Fin c.count) (v : Fin (d.b i)) := e.localMap i '' d.V i v
  obtain ⟨G,fixed,_,parents,off⟩ := cap d.a d.b W V d.parent
    (fun i w => (d.compact i w).image (e.localMap i).continuous)
    (fun i w => Set.image_mono (d.nesting i w))
    (fun i v _ => transported_frame d e (fun j hj f x hx y hy =>
      (small j hj f x hx y hy).trans (min_le_left _ _)) i v)
  obtain ⟨q,eq,outside⟩ := extend_by_identity sourceSolid source_compact.isClosed G fixed
  have qholds := ambient_holds S root c G parents q eq outside
  let before : Step S := ⟨d.length,d.positive,e.ambient,e.old⟩
  let finalStep : Step S := ⟨d.length,d.positive,e.ambient.trans q,holds_comp e.old qholds⟩
  let T := next g S before
  let U := next g S finalStep
  have rT : Root T := advance_raw_image hg S before colourThree S.depth root
  have rU : Root U := advance_raw_image hg S finalStep colourThree S.depth root
  have marks (s : ValidAddress) : s.val ∈ mark U ↔ s.val ∈ mark T := Iff.rfl
  have unedited (s : ValidAddress) : T.cell s = e.ambient '' preliminary g S d.length s :=
    next_cell g S before s
  have corrected (s : ValidAddress) : U.cell s = q '' T.cell s := by
    rw [unedited]
    have cell_eq := next_cell g S finalStep s
    change U.cell s = (q ∘ e.ambient) '' preliminary g S d.length s at cell_eq
    exact cell_eq.trans
      (Set.image_image (q : E3 → E3) (e.ambient : E3 → E3) (preliminary g S d.length s)).symm
  have joint (s t : ValidAddress) : T.cell s ∩ T.cell t =
      e.ambient '' (preliminary g S d.length s ∩ preliminary g S d.length t) := by
    rw [unedited,unedited,image_pair _ e.ambient.injective]
  have fix (x : E3) (hx : x ∈ frontier sourceSolid) : q x = x := outside hx.2
  have stable_pair (s t : ValidAddress) (hs : s.val ∈ mark T) (ht : t.val ∉ mark T) :
      U.cell s ∩ U.cell t = T.cell s ∩ T.cell t := by
    rw [corrected,corrected,image_pair _ q.injective]
    have fixedPair : EqOn q id (T.cell s ∩ T.cell t) := by
      intro y hy
      exact fix y ((boundary_marks T rT).symm.subset ⟨⟨s,hs,hy.1⟩,⟨t,ht,hy.2⟩⟩)
    exact fixedPair.image_eq.trans (Set.image_id _)
  have reps (s : ValidAddress) (hs : s.val ∈ mark T) : ∃ i w,
      T.cell s = location c i '' W i w := by
    obtain ⟨i,w,hrep⟩ := d.finest s hs
    refine ⟨i,w,?_⟩
    rw [unedited,← hrep]
    change e.ambient '' (location c i '' d.W i w) = location c i '' (e.localMap i '' d.W i w)
    rw [Set.image_image,Set.image_image]
    exact (show EqOn (e.ambient ∘ location c i) (location c i ∘ e.localMap i) (d.W i w) from
      fun x _ => e.eval i x).image_eq
  have guarded (s : ValidAddress) (hs : s.val ∈ mark T)
      (hit : (T.cell s ∩ frontier sourceSolid).Nonempty) : Disjoint (U.cell s) K := by
    obtain ⟨i,w,rep⟩ := reps s hs
    obtain ⟨y,hyS,hyR⟩ := hit
    obtain ⟨z,hz,ez⟩ := rep.subset hyS
    have touched : (((Subtype.val : c.cell i → Source) ⁻¹' rim) ∩ W i w).Nonempty :=
      ⟨z,show location c i z ∈ frontier sourceSolid from ez.symm ▸ hyR,hz⟩
    apply disjoint_left.mpr
    rintro x hx hk
    obtain ⟨v,hv,rfl⟩ := (corrected s).subset hx
    obtain ⟨u,hu,rfl⟩ := rep.subset hv
    have bad : u.val ∈ ⋃ i, (Subtype.val : c.cell i → Source) ''
        touchingUnion (Subtype.val ⁻¹' rim) (W i) :=
      mem_iUnion.mpr ⟨i,u,mem_iUnion₂.mpr ⟨w,touched,hu⟩,rfl⟩
    apply disjoint_left.mp off ⟨u.val,bad,rfl⟩
    change (G u.val).val ∈ K
    rw [← eq]
    exact hk
  refine ⟨finalStep,?_,?_⟩
  · intro x hx
    obtain ⟨⟨s,hs,xs⟩,⟨t,ht,xt⟩⟩ := (boundary_marks T rT).subset hx
    have pairhit := (joint s t).subset (show x ∈ T.cell s ∩ T.cell t from ⟨xs,xt⟩)
    obtain ⟨a,ha,_⟩ := pairhit
    obtain ⟨j,hj,f,sub⟩ := d.pair s t hs ht ⟨a,ha⟩
    have smallPair : T.cell s ∩ T.cell t ⊆ Whole p h j f := (joint s t).subset.trans (placed e sub)
    have kept := stable_pair s t hs ht
    refine ⟨s,t,kept.symm.subset ⟨xs,xt⟩,?_⟩
    intro u hu v hv
    exact (small j hj f u (smallPair (kept.subset hu)) v (smallPair (kept.subset hv))).trans (min_le_right _ _)
  · intro x hx
    obtain ⟨s,hs,xs⟩ := marked_cover U rU (interior_subset (inside hx))
    refine ⟨s,xs,?_⟩
    intro y hy
    have inB := marked_inside U rU hs hy
    by_contra out
    have fr := (mem_frontier_iff_notMem_interior inB).mpr out
    obtain ⟨z,hz,ez⟩ := (corrected s).subset hy
    have zy : z = y := q.injective (ez.trans (fix y fr).symm)
    exact disjoint_left.mp (guarded s ((marks s).mp hs) ⟨y,zy ▸ hz,fr⟩) xs hx

theorem operation {g : Ambient} (hg : Advances g)
    (geometry : ∀ S : State, Root S → Nonempty (Geometry g S)) : FiniteOperation g := by
  intro S root k
  obtain ⟨spec⟩ := geometry S root
  exact block hg S root spec (request k) (request_compact k) (request_interior k)
    (show 0 < (1/2 : ℝ)^(k+1) by positivity)

end RauzyN4.R148AdaptiveProtectedBlock
