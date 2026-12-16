import Mathlib.Analysis.Convex.PathConnected
import RauzyN4.MainlineCertifiedCore
import RauzyN4.R148ActualExteriorNeighborhoodCover
import RauzyN4.R148AllActualOpenPortComponents
import RauzyN4.R148ActualStoppingCellSmallPathHomotopy
import RauzyN4.R148ArbitraryEndpointClosedSegmentation
import RauzyN4.R148AllThresholdSingleCellPathSegmentation
import RauzyN4.R148ActualSafeStoppingRemainders


section PairwiseSourceBinding

/-! Exact pairwise co-embedding of full-space mixed-source stopping cells.
Twelve root-contact certificates suffice; six balanced parent contacts
are singletons. No common ancestor of the ENTIRE global family is assumed. -/
noncomputable section
open Set Topology
open scoped Classical unitInterval
namespace RauzyN4.GlobalPairEmbedding
open OriginalStopping AffineCylinderInteriors R148ActualRecursivePortAffine
open R148ActualCofinalStoppingCores R148AllStoppingPairModelsLPC
open R148AllActualOpenPortComponents
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev GCell := Z4 × OriginalStopping.Blocks

def globalCell (c : GCell) : Set stablePlane :=
  planeLatticeShift c.1 '' planeCell c.2

def GlobalStops (q : ℕ) (c : GCell) : Prop := IsA3 c.1 ∧ StopsAt q c.2

theorem globalCell_compact (c : GCell) : IsCompact (globalCell c) :=
  (whole_planeCell_isCompact c.2).image (planeLatticeShift c.1).continuous

theorem globalCell_closed (c : GCell) : IsClosed (globalCell c) :=
  (globalCell_compact c).isClosed

theorem globalCell_subset_parent (c : GCell) (hc : IsA3 c.1) :
    globalCell c ⊆ planeTranslate c.1 := by
  rw [globalCell, ← planeLatticeShift_tile hc]
  apply Set.image_mono
  rw [planeCell_eq_planeCylinder]
  exact planeCylinder_subset_tile _

/-- These are full return-word prefixes, not sample points. -/
def rootPrefix0 : Fin 12 → OriginalStopping.Blocks :=
  ![[3],[2,0],[1,0,0],[2],[1,0],[1],
    [0,0],[0,0,0],[0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]
def rootPrefix1 : Fin 12 → OriginalStopping.Blocks :=
  ![[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0],[0,0,0],[0,0],
    [1],[1,0],[2],[1,0,0],[2,0],[3]]

theorem root_pair_integer_certificate (r : Fin 12) :
    (word (rootPrefix1 r)).length = (word (rootPrefix0 r)).length ∧
    wordShift (word (rootPrefix1 r)) = wordShift (word (rootPrefix0 r)) +
      (integerM^[(word (rootPrefix0 r)).length]) (rootAt r) := by
  fin_cases r <;> decide +kernel

theorem stopsAt_own_length (b : OriginalStopping.Blocks) :
    StopsAt (word b).length b := by
  refine ⟨le_rfl, ?_, ?_⟩
  · constructor
    · intro h; subst b; rfl
    · intro h
      have hb := blocks_length_le_word_length b
      have hz : b.length = 0 := by omega
      cases b with
      | nil => rfl
      | cons i bs => simp at hz
  · intro hb
    rw [word_dropLast_decomposition b hb, List.length_append, returnWord_length]
    omega

theorem stopsAt_prefix (a b : OriginalStopping.Blocks) (q : ℕ) (hb : StopsAt q b) :
    StopsAt ((word a).length + q) (a ++ b) := by
  by_cases hq : q = 0
  · subst q
    have he : b = [] := hb.empty_iff.mpr rfl
    subst b
    simpa only [List.append_nil, Nat.add_zero] using stopsAt_own_length a
  have hbn : b ≠ [] := fun h => hq (hb.empty_iff.mp h)
  refine ⟨?_, ?_, ?_⟩
  · rw [word_append, List.length_append]
    exact Nat.add_le_add_left hb.length_lower _
  · simp [hbn, hq]
  · intro _
    rw [List.dropLast_append_of_ne_nil hbn, word_append, List.length_append]
    exact Nat.add_lt_add_left (hb.previous_lt hbn) _

theorem prefix_shift_homeomorph (a b : OriginalStopping.Blocks) (d : Z4)
    (hlen : (word b).length = (word a).length)
    (hshift : wordShift (word b) = wordShift (word a) +
      (integerM^[(word a).length]) d) :
    (planeLatticeShift d).trans (wordHomeomorph (word a)) = wordHomeomorph (word b) := by
  apply Homeomorph.ext
  intro x
  apply Subtype.ext
  change (wordHomeomorph (word a) (planeLatticeShift d x) : R4) =
    (wordHomeomorph (word b) x : R4)
  rw [wordHomeomorph_formula, wordHomeomorph_formula, hlen, hshift, proj_add]
  change proj (wordShift (word a)) + (H^[(word a).length]) (proj d + (x : R4)) = _
  rw [iterate_add, iterate_proj]
  abel

theorem root_pair_whole_descendant_binding (r : Fin 12) (b : OriginalStopping.Blocks) :
    wordHomeomorph (word (rootPrefix0 r)) '' globalCell (rootAt r,b) =
      planeCell (rootPrefix1 r ++ b) := by
  rw [globalCell, Set.image_image]
  have he := prefix_shift_homeomorph (rootPrefix0 r) (rootPrefix1 r) (rootAt r)
    (root_pair_integer_certificate r).1 (root_pair_integer_certificate r).2
  change ((planeLatticeShift (rootAt r)).trans
    (wordHomeomorph (word (rootPrefix0 r)))) '' planeCell b = _
  rw [he, ← planeCell_append]

theorem shift_difference (a b : Z4) (x : stablePlane) :
    (planeLatticeShift a).symm (planeLatticeShift b x) = planeLatticeShift (b-a) x := by
  apply Subtype.ext
  change (proj b + (x : R4)) - proj a = proj (b-a) + (x : R4)
  rw [proj_sub]
  abel

theorem shift_back_cell (a b : Z4) (w : OriginalStopping.Blocks) :
    (planeLatticeShift a).symm '' globalCell (b,w) = globalCell (b-a,w) := by
  rw [globalCell, globalCell, Set.image_image]
  exact Set.image_congr (fun x _ => shift_difference a b x)

theorem zero_source_cell (w : OriginalStopping.Blocks) : globalCell (0,w) = planeCell w := by
  have he : planeLatticeShift 0 = Homeomorph.refl stablePlane := by
    apply Homeomorph.ext
    intro x
    apply Subtype.ext
    change proj 0 + (x : R4) = (x : R4)
    rw [proj_zero, zero_add]
  rw [globalCell, he]
  exact Set.image_id _

/-- Every non-singleton global pair admits ONE ambient chart mapping both
ENTIRE cells to genuine central stopping cells at one common threshold. -/
theorem global_pair_singleton_or_coembedded
    (q : ℕ) (a b : GCell) (ha : GlobalStops q a) (hb : GlobalStops q b) :
    (globalCell a ∩ globalCell b).Subsingleton ∨
      ∃ (n : ℕ) (u v : OriginalStopping.Blocks) (e : stablePlane ≃ₜ stablePlane),
        StopsAt n u ∧ StopsAt n v ∧
        e '' globalCell a = planeCell u ∧ e '' globalCell b = planeCell v := by
  by_cases hab : a.1 = b.1
  · right
    refine ⟨q,a.2,b.2,(planeLatticeShift a.1).symm,ha.2,hb.2,?_,?_⟩
    · change (planeLatticeShift a.1).symm '' globalCell (a.1,a.2) = _
      rw [shift_back_cell, sub_self, zero_source_cell]
    · change (planeLatticeShift a.1).symm '' globalCell (b.1,b.2) = _
      rw [shift_back_cell, ← hab, sub_self, zero_source_cell]
  by_cases hnon : (globalCell a ∩ globalCell b).Nonempty
  · obtain ⟨x,hxa,hxb⟩ := hnon
    have hpa := globalCell_subset_parent a ha.1 hxa
    have hpb := globalCell_subset_parent b hb.1 hxb
    have hn := neighbor_mem_eighteen
      (R148ActualExteriorIncidentConnectivity.incident_difference_neighbor
        (show R148ActualSingletonIncidence.actualIncident (x : R4) a.1 from ⟨ha.1,hpa⟩)
        (show R148ActualSingletonIncidence.actualIncident (x : R4) b.1 from ⟨hb.1,hpb⟩) hab)
    rw [shifts_split.1, Finset.mem_union] at hn
    rcases hn with hroot | hbalanced
    · rw [← rootAt_range] at hroot
      obtain ⟨r,_,hr⟩ := Finset.mem_image.mp hroot
      right
      let e : stablePlane ≃ₜ stablePlane := (planeLatticeShift a.1).symm.trans
        (wordHomeomorph (word (rootPrefix0 r)))
      refine ⟨(word (rootPrefix0 r)).length+q,
        rootPrefix0 r ++ a.2,rootPrefix1 r ++ b.2,e,
        stopsAt_prefix _ _ q ha.2,?_,?_,?_⟩
      · simpa only [(root_pair_integer_certificate r).1] using
          stopsAt_prefix (rootPrefix1 r) b.2 q hb.2
      · change (fun z => wordHomeomorph (word (rootPrefix0 r))
          ((planeLatticeShift a.1).symm z)) '' globalCell a = _
        rw [← Set.image_image]
        change wordHomeomorph (word (rootPrefix0 r)) ''
          ((planeLatticeShift a.1).symm '' globalCell (a.1,a.2)) = _
        rw [shift_back_cell, sub_self, zero_source_cell, ← planeCell_append]
      · change (fun z => wordHomeomorph (word (rootPrefix0 r))
          ((planeLatticeShift a.1).symm z)) '' globalCell b = _
        rw [← Set.image_image]
        change wordHomeomorph (word (rootPrefix0 r)) ''
          ((planeLatticeShift a.1).symm '' globalCell (b.1,b.2)) = _
        rw [shift_back_cell, ← hr, root_pair_whole_descendant_binding]
    · left
      have hone (z : stablePlane) (hz : z ∈ globalCell a ∩ globalCell b) :
          (z : R4) - latticeVec a.1 = balancedPoint (b.1-a.1) := by
        have hz0 := globalCell_subset_parent a ha.1 hz.1
        have hz1 := globalCell_subset_parent b hb.1 hz.2
        have hpair : (z : R4)-latticeVec a.1 ∈ originalTile ∩ translatedTile (b.1-a.1) :=
          ⟨hz0, (R148ActualExteriorIncidentConnectivity.mem_tile_sub_translation z.val a.1 b.1).mpr hz1⟩
        rw [balanced_contact_eq_singleton hbalanced] at hpair
        exact hpair
      intro z hz w hw
      apply Subtype.ext
      have he := congrArg (fun t : R4 => t + latticeVec a.1)
        ((hone z hz).trans (hone w hw).symm)
      simpa only [sub_add_cancel] using he
  · left
    exact (Set.not_nonempty_iff_eq_empty.mp hnon) ▸ Set.subsingleton_empty

/-- The original central all-threshold pair theorem now applies to every
mixed-source pair. No caller classifier is a hypothesis. -/
theorem global_pair_compact_lpc
    (q : ℕ) (a b : GCell) (ha : GlobalStops q a) (hb : GlobalStops q b) :
    IsCompact (globalCell a ∩ globalCell b) ∧
      LocallyPathConnectedSpace ↥(globalCell a ∩ globalCell b) := by
  refine ⟨(globalCell_compact a).inter_right (globalCell_closed b),?_⟩
  rcases global_pair_singleton_or_coembedded q a b ha hb with hs | ⟨n,u,v,e,hu,hv,hea,heb⟩
  · letI : Finite ↥(globalCell a ∩ globalCell b) := hs.finite.to_subtype
    infer_instance
  · have himage : e '' (globalCell a ∩ globalCell b) = planeCell u ∩ planeCell v := by
      rw [Set.image_inter e.injective, hea,heb]
    let h : ↥(globalCell a ∩ globalCell b) ≃ₜ ↥(planeCell u ∩ planeCell v) :=
      (e.image _).trans (Homeomorph.setCongr himage)
    letI := (actual_stopping_pair_compact_locallyPathConnected n u v hu hv).2
    exact h.symm.isQuotientMap.locallyPathConnectedSpace

private def zerothMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : ZerothHomotopy X → ZerothHomotopy Y :=
  ZerothHomotopy.lift (fun x => ZerothHomotopy.mk (e x))
    (fun {x y} p => Quotient.sound ⟨p.map e.continuous⟩)

private theorem finite_zeroth_of_homeomorph {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [Finite (ZerothHomotopy Y)]
    (e : X ≃ₜ Y) : Finite (ZerothHomotopy X) := by
  apply Finite.of_surjective (zerothMap e.symm)
  intro z
  obtain ⟨x,rfl⟩ := ZerothHomotopy.mk_surjective z
  refine ⟨ZerothHomotopy.mk (e x),?_⟩
  change ZerothHomotopy.mk (e.symm (e x)) = ZerothHomotopy.mk x
  rw [e.symm_apply_apply]

theorem global_pair_open_components_finite
    (q : ℕ) (a b : GCell) (ha : GlobalStops q a) (hb : GlobalStops q b)
    (P0 : Set stablePlane) (hP0 : globalCell a ∪ globalCell b ⊆ P0) :
    Finite (ZerothHomotopy ↥((globalCell a ∩ globalCell b) ∩ interior P0)) := by
  rcases global_pair_singleton_or_coembedded q a b ha hb with hs | ⟨n,u,v,e,hu,hv,hea,heb⟩
  · letI : Finite ↥((globalCell a ∩ globalCell b) ∩ interior P0) :=
      (hs.finite.subset Set.inter_subset_left).to_subtype
    exact Finite.of_surjective ZerothHomotopy.mk ZerothHomotopy.mk_surjective
  · have hP : planeCell u ∪ planeCell v ⊆ e '' P0 := by
      rw [← hea,← heb,← Set.image_union]
      exact Set.image_mono hP0
    letI := (all_threshold_actual_open_pair_components_finite n u v hu hv (e '' P0) hP).1
    have heq : e '' ((globalCell a ∩ globalCell b) ∩ interior P0) =
        (planeCell u ∩ planeCell v) ∩ interior (e '' P0) := by
      rw [Set.image_inter e.injective,Set.image_inter e.injective,hea,heb,e.image_interior]
    exact finite_zeroth_of_homeomorph ((e.image _).trans (Homeomorph.setCongr heq))

end RauzyN4.GlobalPairEmbedding
end
end PairwiseSourceBinding


section GlobalUnitControl

noncomputable section
open Set Topology
open scoped Classical unitInterval
namespace RauzyN4.GlobalCellControl
open OriginalStopping GlobalPairEmbedding MainlineOpenCellConsequences
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

theorem shift_dist (s : Z4) (x y : stablePlane) :
    dist (planeLatticeShift s x) (planeLatticeShift s y) = dist x y := by
  change dist (proj s + (x : R4)) (proj s + (y : R4)) = dist (x : R4) (y : R4)
  exact dist_add_left _ _ _

theorem unshift_dist (s : Z4) (x y : stablePlane) :
    dist ((planeLatticeShift s).symm x) ((planeLatticeShift s).symm y) = dist x y := by
  rw [← shift_dist s ((planeLatticeShift s).symm x) ((planeLatticeShift s).symm y),
    (planeLatticeShift s).apply_symm_apply,(planeLatticeShift s).apply_symm_apply]

theorem unshift_mem (c : GCell) {x : stablePlane} (hx : x ∈ globalCell c) :
    (planeLatticeShift c.1).symm x ∈ planeCell c.2 := by
  obtain ⟨z,hz,rfl⟩ := hx
  simpa only [(planeLatticeShift c.1).symm_apply_apply] using hz

theorem globalCell_regular_closed (c : GCell) :
    closure (interior (globalCell c)) = globalCell c := by
  rw [globalCell, ← (planeLatticeShift c.1).image_interior,
    ← (planeLatticeShift c.1).image_closure, planeCell_regular_closed]

theorem globalCell_interior_simplyConnected (c : GCell) :
    SimplyConnectedSpace ↥(interior (globalCell c)) := by
  change IsSimplyConnected (interior (globalCell c))
  rw [globalCell, ← (planeLatticeShift c.1).image_interior]
  exact (planeLatticeShift c.1).isSimplyConnected_image.mpr
    (original_cell_interior_simplyConnected c.2)

theorem globalCell_open_cut_simplyConnected
    (c : GCell) (P0 : Set stablePlane) (hCP : globalCell c ⊆ P0) :
    SimplyConnectedSpace ↥(globalCell c ∩ interior P0) := by
  let e := planeLatticeShift c.1
  let Q : Set stablePlane := e.symm '' P0
  have hQ : planeCell c.2 ⊆ Q := by
    intro x hx
    exact ⟨e x,hCP ⟨x,hx,rfl⟩,e.symm_apply_apply x⟩
  have heQ : e '' Q = P0 := by
    ext x
    constructor
    · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩
      simpa only [e.apply_symm_apply] using hz
    · intro hx
      exact ⟨e.symm x,⟨x,hx,rfl⟩,e.apply_symm_apply x⟩
  have heq : e '' (planeCell c.2 ∩ interior Q) = globalCell c ∩ interior P0 := by
    rw [Set.image_inter e.injective,e.image_interior,heQ]
    rfl
  letI := original_cell_open_cut_simplyConnected c.2 Q hQ
  exact ((e.image _).trans (Homeomorph.setCongr heq)).symm.toHomotopyEquiv.simplyConnectedSpace

/-- Translation preserves all metric bounds and exact strip boundary values. -/
theorem globalCell_uniform_small_subpath_strip (c : GCell) :
    ∀ ε : ℝ, 0 < ε → ∃ δ > 0, δ ≤ ε ∧
      ∀ z ∈ globalCell c,
        ∀ a b : stablePlane, ∀ γ : Path a b, ∀ l r : I, l < r →
          ∀ q : Path (γ l) (γ r),
            (∀ t ∈ Icc l r, γ t ∈ globalCell c ∩ Metric.ball z δ) →
            (∀ v, q v ∈ globalCell c ∩ Metric.ball z δ) →
            ∃ S : C(I × I, stablePlane),
              (∀ u, S (l,u) = γ l) ∧ (∀ u, S (r,u) = γ r) ∧
              (∀ t ∈ Icc l r, S (t,0) = γ t) ∧
              (∀ v, S (Set.Icc.convexComb l r v,1) = q v) ∧
              ∀ t : I × I, S t ∈ globalCell c ∩ Metric.ball z ε := by
  intro ε hε
  obtain ⟨δ,hδ,hδε,hfill⟩ :=
    R148ActualStoppingCellSmallPathHomotopy.originalStopping_planeCell_uniform_small_subpath_strip
      c.2 ε hε
  refine ⟨δ,hδ,hδε,?_⟩
  intro z hz a b γ l r hlr q hγ hq
  let e := planeLatticeShift c.1
  let γ' := γ.map e.symm.continuous
  let q' := q.map e.symm.continuous
  have hγ' (t : I) (ht : t ∈ Icc l r) :
      γ' t ∈ planeCell c.2 ∩ Metric.ball (e.symm z) δ := by
    refine ⟨unshift_mem c (hγ t ht).1,?_⟩
    change dist (e.symm (γ t)) (e.symm z) < δ
    rw [unshift_dist]
    exact (hγ t ht).2
  have hq' (v : I) : q' v ∈ planeCell c.2 ∩ Metric.ball (e.symm z) δ := by
    refine ⟨unshift_mem c (hq v).1,?_⟩
    change dist (e.symm (q v)) (e.symm z) < δ
    rw [unshift_dist]
    exact (hq v).2
  obtain ⟨S,hSl,hSr,hSb,hSt,hSc⟩ :=
    hfill (e.symm z) (unshift_mem c hz) (e.symm a) (e.symm b) γ' l r hlr q' hγ' hq'
  let T : C(I × I,stablePlane) := (e : C(stablePlane,stablePlane)).comp S
  refine ⟨T,?_,?_,?_,?_,?_⟩
  · intro u
    change e (S (l,u)) = γ l
    rw [hSl]
    exact e.apply_symm_apply _
  · intro u
    change e (S (r,u)) = γ r
    rw [hSr]
    exact e.apply_symm_apply _
  · intro t ht
    change e (S (t,0)) = γ t
    rw [hSb t ht]
    exact e.apply_symm_apply _
  · intro v
    change e (S (Set.Icc.convexComb l r v,1)) = q v
    rw [hSt]
    exact e.apply_symm_apply _
  · intro t
    refine ⟨⟨S t,(hSc t).1,rfl⟩,?_⟩
    change dist (e (S t)) z < ε
    rw [← e.apply_symm_apply z,shift_dist]
    exact (hSc t).2

end RauzyN4.GlobalCellControl
end
end GlobalUnitControl

section GlobalUnitArbitrary

/-!
Arbitrary-endpoint E1 for a literal finite union of complete stopping cells
and one additional complete cell. Compactness and closedness are derived
from the actual cells; local path connectedness of their whole attachment
is the natural geometric input of this generic theorem.

Every off-old parameter component is obtained from the continuous path.
The at most two terminal components are retained identically. A single
graded family replaces the remaining short excursions, and FA proves its
global continuity. A finite endpoint partition controls every whole subpath.
No component, strip family, final homotopy, or finite partition is supplied.

The final instance uses FD for the complete fixed second predecessor domain.
No all-layer attachment classifier, individual-old-cell subdivision, or
uniform local loop nullhomotopy is established here.
Uncompiled staging candidate; root exclusively owns native verification.
-/

noncomputable section
open Set Filter Topology
open scoped Classical unitInterval

namespace RauzyN4.GlobalArbitraryEndpointSegmentation
open GlobalPairEmbedding GlobalCellControl
open OriginalStopping
open R148ActualCofinalStoppingCores

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private def oldUnion (old : Finset GCell) : Set stablePlane :=
  ⋃ b ∈ old, globalCell b

private theorem oldUnion_compact (old : Finset GCell) : IsCompact (oldUnion old) :=
  old.isCompact_biUnion (fun b _ => globalCell_compact b)

private theorem oldUnion_closed (old : Finset GCell) : IsClosed (oldUnion old) :=
  (oldUnion_compact old).isClosed

private theorem attachment_uniform_paths (old : Finset GCell) (blocks : GCell)
    (hl : LocallyPathConnectedSpace ↥(oldUnion old ∩ globalCell blocks)) :
    ∀ ε > 0, ∃ δ > 0,
      ∀ x ∈ oldUnion old ∩ globalCell blocks,
      ∀ y ∈ oldUnion old ∩ globalCell blocks, dist x y < δ →
        ∃ q : Path x y, ∀ t,
          q t ∈ oldUnion old ∩ globalCell blocks ∧ dist (q t) x < ε := by
  let S : Set stablePlane := oldUnion old ∩ globalCell blocks
  letI : CompactSpace ↥S := isCompact_iff_compactSpace.mp
    ((oldUnion_compact old).inter_right (globalCell_closed blocks))
  letI : LocallyPathConnectedSpace ↥S := hl
  intro ε hε
  obtain ⟨δ, hδ, hpath⟩ := compact_locallyPathConnected_uniform_paths (X := ↥S) ε hε
  refine ⟨δ, hδ, ?_⟩
  intro x hx y hy hxy
  let a : ↥S := ⟨x, hx⟩
  let b : ↥S := ⟨y, hy⟩
  obtain ⟨q, hq⟩ := hpath a b hxy
  refine ⟨q.map continuous_subtype_val, ?_⟩
  intro t
  exact ⟨(q t).property, hq t⟩

/- Distinct actual component SETS are the indices. The open Ioo associated
with a terminal leaves only its original endpoint out, which is fixed. -/
private theorem arbitrary_component_family
    {x y : stablePlane} (old : Finset GCell) (blocks : GCell)
    (p : Path x y) (hcover : ∀ t : I, p t ∈ oldUnion old ∪ globalCell blocks) :
    ∃ (J : Type) (l r : J → I) (T : Set J),
      (∀ j, l j < r j) ∧
      Pairwise (fun j k => Disjoint (Ioo (l j) (r j)) (Ioo (l k) (r k))) ∧
      (∀ j, ∀ t ∈ Ioo (l j) (r j), p t ∉ oldUnion old) ∧
      (∀ t ∈ Ioo (0 : I) 1, p t ∉ oldUnion old →
        ∃ j, t ∈ Ioo (l j) (r j)) ∧
      (∀ j, ∀ t ∈ Icc (l j) (r j), p t ∈ globalCell blocks) ∧
      (∀ j, j ∉ T → p (l j) ∈ oldUnion old ∩ globalCell blocks ∧
        p (r j) ∈ oldUnion old ∩ globalCell blocks) ∧ T.Finite := by
  classical
  let O : Set I := (p ⁻¹' oldUnion old)ᶜ
  let J : Type := {S : Set I // ∃ z ∈ O, S = connectedComponentIn O z}
  have hrepresentative (j : J) : ∃ z ∈ O, j.val = connectedComponentIn O z :=
    j.property
  choose z hz hset using hrepresentative
  have hextract (j : J) : ∃ a b : I, a < b ∧
      Ioo a b ⊆ j.val ∧
      (∀ t ∈ j.val, t ∈ Ioo (0 : I) 1 → t ∈ Ioo a b) ∧
      (∀ t ∈ Icc a b, p t ∈ globalCell blocks) ∧
      ((p a ∈ oldUnion old ∧ p b ∈ oldUnion old) ∨
        (0 : I) ∈ j.val ∨ (1 : I) ∈ j.val) := by
    obtain ⟨a, b, hab, hc⟩ :=
      RauzyN4.R148ActualExcursionIntervals.closed_cover_excursion_interval_classification
        p (oldUnion old) (globalCell blocks) (oldUnion_closed old)
        (globalCell_closed blocks) hcover (z j) (hz j)
    rcases hc with ⟨hc, ha, hb, hw⟩ | ⟨hc, hb, hw⟩ | ⟨hc, ha, hw⟩ | ⟨hc, hw⟩
    · refine ⟨a, b, hab, ?_, ?_, hw, Or.inl ⟨ha.1, hb.1⟩⟩
      · intro t ht
        rw [hset j, hc]
        exact ht
      · intro t ht _
        rw [hset j, hc] at ht
        exact ht
    · have h0b : (0 : I) < b := lt_of_le_of_lt unitInterval.nonneg' hab
      refine ⟨0, b, h0b, ?_, ?_, hw, Or.inr (Or.inl ?_)⟩
      · intro t ht
        rw [hset j, hc]
        exact ⟨ht.1.le, ht.2⟩
      · intro t ht hi
        rw [hset j, hc] at ht
        exact ⟨hi.1, ht.2⟩
      · rw [hset j, hc]
        exact ⟨le_rfl, h0b⟩
    · have ha1 : a < (1 : I) := lt_of_lt_of_le hab unitInterval.le_one'
      refine ⟨a, 1, ha1, ?_, ?_, hw, Or.inr (Or.inr ?_)⟩
      · intro t ht
        rw [hset j, hc]
        exact ⟨ht.1, ht.2.le⟩
      · intro t ht hi
        rw [hset j, hc] at ht
        exact ⟨ht.1, hi.2⟩
      · rw [hset j, hc]
        exact ⟨ha1, le_rfl⟩
    · have h01 : (0 : I) < 1 := by change (0 : ℝ) < 1; norm_num
      refine ⟨0, 1, h01, ?_, (fun _ _ hi => hi),
        (fun t _ => hw t), Or.inr (Or.inl ?_)⟩
      · intro t _
        rw [hset j, hc]
        exact mem_univ _
      · rw [hset j, hc]
        exact mem_univ _
  choose l r hlt hsub hinterior hwhole hterminal using hextract
  have component_eq (j k : J) (t : I) (hj : t ∈ j.val) (hk : t ∈ k.val) : j = k := by
    have hj' : t ∈ connectedComponentIn O (z j) := (hset j) ▸ hj
    have hk' : t ∈ connectedComponentIn O (z k) := (hset k) ▸ hk
    apply Subtype.ext
    exact (hset j).trans (((connectedComponentIn_eq hj').trans
      (connectedComponentIn_eq hk').symm).trans (hset k).symm)
  have hdisj : Pairwise
      (fun j k : J => Disjoint (Ioo (l j) (r j)) (Ioo (l k) (r k))) := by
    intro j k hjk
    apply Set.disjoint_left.mpr
    intro t htj htk
    exact hjk (component_eq j k t (hsub j htj) (hsub k htk))
  let T : Set J := {j | ¬(p (l j) ∈ oldUnion old ∧ p (r j) ∈ oldUnion old)}
  have h0finite : ({j : J | (0 : I) ∈ j.val} : Set J).Finite := by
    apply Set.Subsingleton.finite
    intro j hj k hk
    exact component_eq j k 0 hj hk
  have h1finite : ({j : J | (1 : I) ∈ j.val} : Set J).Finite := by
    apply Set.Subsingleton.finite
    intro j hj k hk
    exact component_eq j k 1 hj hk
  have hT : T.Finite := (h0finite.union h1finite).subset (by
    intro j hj
    rcases hterminal j with h | h
    · exact False.elim (hj h)
    · exact h)
  refine ⟨J, l, r, T, hlt, hdisj, ?_, ?_, hwhole, ?_, hT⟩
  · intro j t ht
    exact connectedComponentIn_subset O (z j) ((hset j) ▸ hsub j ht)
  · intro t hi ht
    let j : J := ⟨connectedComponentIn O t, t, ht, rfl⟩
    refine ⟨j, hinterior j t ?_ hi⟩
    exact mem_connectedComponentIn ht
  · intro j hj
    have he : p (l j) ∈ oldUnion old ∧ p (r j) ∈ oldUnion old := not_not.mp hj
    exact ⟨⟨he.1, hwhole j (l j) ⟨le_rfl, (hlt j).le⟩⟩,
      ⟨he.2, hwhole j (r j) ⟨(hlt j).le, le_rfl⟩⟩⟩

private def errorScale (ρ : ℝ) (n : ℕ) : ℝ := (ρ / 3) * (1 / 2 : ℝ) ^ n

private theorem errorScale_pos {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    0 < errorScale ρ n :=
  mul_pos (div_pos hρ (by norm_num)) (pow_pos (by norm_num) n)

private theorem errorScale_antitone {ρ : ℝ} (hρ : 0 < ρ) :
    Antitone (errorScale ρ) := by
  apply antitone_nat_of_succ_le
  intro n
  have hn : 0 < errorScale ρ n := errorScale_pos hρ n
  change (ρ / 3) * (1 / 2 : ℝ) ^ (n + 1) ≤ errorScale ρ n
  rw [pow_succ, ← mul_assoc]
  change errorScale ρ n * (1 / 2 : ℝ) ≤ errorScale ρ n
  linarith

private theorem errorScale_tendsto (ρ : ℝ) :
    Tendsto (errorScale ρ) atTop (𝓝 (0 : ℝ)) := by
  have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) < 1)
  change Tendsto (fun n : ℕ => (ρ / 3) * (1 / 2 : ℝ) ^ n) atTop (𝓝 (0 : ℝ))
  simpa only [mul_zero] using hpow.const_mul (ρ / 3)

private def decreasingThreshold (thresholdBase : ℕ → ℝ) : ℕ → ℝ
  | 0 => thresholdBase 0
  | n + 1 => min (decreasingThreshold thresholdBase n) (thresholdBase (n + 1))

private theorem decreasingThreshold_pos (thresholdBase : ℕ → ℝ) (hthresholdBase : ∀ n, 0 < thresholdBase n) :
    ∀ n, 0 < decreasingThreshold thresholdBase n := by
  intro n
  induction n with
  | zero => exact hthresholdBase 0
  | succ n ih => exact lt_min ih (hthresholdBase (n + 1))

private theorem decreasingThreshold_le (thresholdBase : ℕ → ℝ) (n : ℕ) :
    decreasingThreshold thresholdBase n ≤ thresholdBase n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact min_le_right _ _

private theorem decreasingThreshold_antitone (thresholdBase : ℕ → ℝ) :
    Antitone (decreasingThreshold thresholdBase) :=
  antitone_nat_of_succ_le (fun _ => min_le_left _ _)

private theorem interval_dist_left_le {l r t : I} (ht : t ∈ Icc l r) :
    dist t l ≤ (r : ℝ) - (l : ℝ) := by
  change dist (t : ℝ) (l : ℝ) ≤ (r : ℝ) - (l : ℝ)
  rw [Real.dist_eq, abs_of_nonneg
    (sub_nonneg.mpr (show (l : ℝ) ≤ (t : ℝ) from ht.1))]
  exact sub_le_sub_right (show (t : ℝ) ≤ (r : ℝ) from ht.2) (l : ℝ)

/- The one family is selected before its shrinking-tail modulus.
Terminal components join the finite retained set and carry identity strips. -/
private theorem finite_cell_fixed_shrinking_strips
    {J : Type*} {x y : stablePlane} (old : Finset GCell) (blocks : GCell)
    (hcontact : LocallyPathConnectedSpace ↥(oldUnion old ∩ globalCell blocks))
    (ρ : ℝ) (hρ : 0 < ρ) (p : Path x y) (l r : J → I)
    (hlt : ∀ j, l j < r j)
    (hdisj : Pairwise (fun j k => Disjoint (Ioo (l j) (r j)) (Ioo (l k) (r k))))
    (T : Set J) (hT : T.Finite)
    (hend : ∀ j, j ∉ T → p (l j) ∈ oldUnion old ∩ globalCell blocks ∧
      p (r j) ∈ oldUnion old ∩ globalCell blocks)
    (hcell : ∀ j, ∀ t ∈ Icc (l j) (r j), p t ∈ globalCell blocks) :
    ∃ (H : J → C(I × I, stablePlane)) (τ₀ : ℝ) (L : Set J),
      0 < τ₀ ∧ L = {j | τ₀ ≤ (r j : ℝ) - (l j : ℝ)} ∪ T ∧
      (∀ j u, H j (l j, u) = p (l j)) ∧
      (∀ j u, H j (r j, u) = p (r j)) ∧
      (∀ j, ∀ t ∈ Icc (l j) (r j), H j (t, 0) = p t) ∧
      (∀ j, ∀ t ∈ Icc (l j) (r j), ∀ u, H j (t, u) ∈ globalCell blocks) ∧
      (∀ j, ∀ t ∈ Icc (l j) (r j), ∀ u, dist (H j (t, u)) (p t) < ρ) ∧
      (∀ ε > 0, ∃ τ > 0, ∀ j, (r j : ℝ) - (l j : ℝ) < τ →
        ∀ t ∈ Icc (l j) (r j), ∀ u, dist (H j (t, u)) (p t) < ε) ∧
      L.Finite ∧
      (∀ j, j ∉ L → ∀ t ∈ Icc (l j) (r j), H j (t, 1) ∈ oldUnion old) ∧
      ∀ j, j ∈ L → ∀ z : I × I, H j z = p z.1 := by
  classical
  let e : ℕ → ℝ := errorScale ρ
  have hepos (n : ℕ) : 0 < e n := errorScale_pos hρ n
  have heanti : Antitone e := errorScale_antitone hρ
  have hezero : Tendsto e atTop (𝓝 (0 : ℝ)) := errorScale_tendsto ρ
  have hFB (n : ℕ) :=
    RauzyN4.GlobalCellControl.globalCell_uniform_small_subpath_strip
      blocks (e n) (hepos n)
  choose dB hdB hdBe hfill using hFB
  have hFD (n : ℕ) := attachment_uniform_paths old blocks hcontact (dB n) (hdB n)
  choose dC hdC hpath using hFD
  let η : ℕ → ℝ := fun n => min (e n) (min (dB n) (dC n))
  have hηpos (n : ℕ) : 0 < η n := lt_min (hepos n) (lt_min (hdB n) (hdC n))
  have hηe (n : ℕ) : η n ≤ e n := min_le_left _ _
  have hηB (n : ℕ) : η n ≤ dB n := (min_le_right _ _).trans (min_le_left _ _)
  have hηC (n : ℕ) : η n ≤ dC n := (min_le_right _ _).trans (min_le_right _ _)
  have huc : UniformContinuous p := uniformContinuousOn_univ.mp
    (isCompact_univ.uniformContinuousOn_of_continuous p.continuous.continuousOn)
  have hmodulus (n : ℕ) : ∃ μ > 0, ∀ s t : I,
      dist s t < μ → dist (p s) (p t) < η n := by
    obtain ⟨μ, hμ, hm⟩ := Metric.uniformContinuous_iff.mp huc (η n) (hηpos n)
    exact ⟨μ, hμ, fun s t h => hm (a := s) (b := t) h⟩
  choose μ hμ hclose using hmodulus
  let thresholdBase : ℕ → ℝ := fun n => min (μ n) (e n)
  let τ : ℕ → ℝ := decreasingThreshold thresholdBase
  have hτpos (n : ℕ) : 0 < τ n :=
    decreasingThreshold_pos thresholdBase (fun n => lt_min (hμ n) (hepos n)) n
  have hτanti : Antitone τ := decreasingThreshold_antitone thresholdBase
  have hτμ (n : ℕ) : τ n ≤ μ n :=
    (decreasingThreshold_le thresholdBase n).trans (min_le_left _ _)
  have hτe (n : ℕ) : τ n ≤ e n :=
    (decreasingThreshold_le thresholdBase n).trans (min_le_right _ _)
  let d : J → ℝ := fun j => (r j : ℝ) - (l j : ℝ)
  have hdpos (j : J) : 0 < d j := sub_pos.mpr (hlt j)
  have hfailure (j : J) : ∃ n : ℕ, ¬ d j < τ n := by
    obtain ⟨n, hn⟩ := (hezero.eventually (Iio_mem_nhds (hdpos j))).exists
    refine ⟨n, ?_⟩
    exact not_lt_of_ge (le_of_lt (lt_of_le_of_lt (hτe n) hn))
  let m : J → ℕ := fun j => Nat.find (hfailure j)
  let grade : J → ℕ := fun j => m j - 1
  have hmfail (j : J) : ¬ d j < τ (m j) := Nat.find_spec (hfailure j)
  have hgrade (j : J) (h0 : d j < τ 0) :
      d j < τ (grade j) ∧ ∀ n : ℕ, d j < τ n → n ≤ grade j := by
    have hmpos : 0 < m j := by
      by_contra hm
      have hm0 : m j = 0 := by omega
      apply hmfail j
      rw [hm0]
      exact h0
    have hgm : grade j < m j := by dsimp only [grade]; omega
    have hg : d j < τ (grade j) :=
      not_not.mp (Nat.find_min (hfailure j) hgm)
    refine ⟨hg, ?_⟩
    intro n hn
    have hnm : n < m j := by
      by_contra h
      exact hmfail j (lt_of_lt_of_le hn (hτanti (Nat.le_of_not_gt h)))
    dsimp only [grade]
    omega
  have hdata (j : J) : ∃ S : C(I × I, stablePlane),
      (∀ u, S (l j, u) = p (l j)) ∧
      (∀ u, S (r j, u) = p (r j)) ∧
      (∀ t ∈ Icc (l j) (r j), S (t, 0) = p t) ∧
      (∀ t ∈ Icc (l j) (r j), ∀ u, S (t, u) ∈ globalCell blocks) ∧
      (d j < τ 0 ∧ j ∉ T → ∀ t ∈ Icc (l j) (r j), S (t, 1) ∈ oldUnion old) ∧
      (¬(d j < τ 0 ∧ j ∉ T) → ∀ z : I × I, S z = p z.1) ∧
      ∀ t ∈ Icc (l j) (r j), ∀ u,
        dist (S (t, u)) (p t) < 2 * e (grade j) := by
    by_cases hshort : d j < τ 0 ∧ j ∉ T
    · have h0 : d j < τ 0 := hshort.1
      have hjT : j ∉ T := hshort.2
      have hg : d j < τ (grade j) := (hgrade j h0).1
      have hnear (t : I) (ht : t ∈ Icc (l j) (r j)) :
          dist (p t) (p (l j)) < η (grade j) := by
        apply hclose (grade j) t (l j)
        exact lt_of_le_of_lt (interval_dist_left_le ht)
          (lt_of_lt_of_le hg (hτμ (grade j)))
      have hlr : dist (p (l j)) (p (r j)) < dC (grade j) := by
        rw [dist_comm]
        exact lt_of_lt_of_le (hnear (r j) ⟨(hlt j).le, le_rfl⟩) (hηC (grade j))
      obtain ⟨q, hq⟩ := hpath (grade j) (p (l j)) (hend j hjT).1
        (p (r j)) (hend j hjT).2 hlr
      have hpB (t : I) (ht : t ∈ Icc (l j) (r j)) :
          p t ∈ globalCell blocks ∩ Metric.ball (p (l j)) (dB (grade j)) :=
        ⟨hcell j t ht, Metric.mem_ball.mpr
          (lt_of_lt_of_le (hnear t ht) (hηB (grade j)))⟩
      have hqB (v : I) :
          q v ∈ globalCell blocks ∩ Metric.ball (p (l j)) (dB (grade j)) :=
        ⟨(hq v).1.2, Metric.mem_ball.mpr (hq v).2⟩
      obtain ⟨S, hSl, hSr, hSb, hSt, hSc⟩ := hfill (grade j)
        (p (l j)) (hend j hjT).1.2 x y p (l j) (r j) (hlt j) q hpB hqB
      refine ⟨S, hSl, hSr, hSb, ?_, ?_, ?_, ?_⟩
      · intro t ht u
        exact (hSc (t, u)).1
      · intro _ t ht
        have ht' : t ∈ range (Set.Icc.convexComb (l j) (r j)) := by
          rw [Path.range_subpathAux (l j) (r j), Set.uIcc_of_le (hlt j).le]
          exact ht
        obtain ⟨v, hv⟩ := ht'
        rw [← hv, hSt v]
        exact (hq v).1.1
      · intro h
        exact False.elim (h hshort)
      · intro t ht u
        have hH : dist (S (t, u)) (p (l j)) < e (grade j) :=
          Metric.mem_ball.mp (hSc (t, u)).2
        have hp : dist (p (l j)) (p t) < η (grade j) := by
          rw [dist_comm]
          exact hnear t ht
        have hη := hηe (grade j)
        have htri := dist_triangle (S (t, u)) (p (l j)) (p t)
        linarith
    · let S : C(I × I, stablePlane) :=
        ⟨fun z => p z.1, p.continuous.comp continuous_fst⟩
      refine ⟨S, (fun _ => rfl), (fun _ => rfl), (fun _ _ => rfl),
        ?_, ?_, (fun _ _ => rfl), ?_⟩
      · intro t ht u
        exact hcell j t ht
      · intro h
        exact False.elim (hshort h)
      · intro t ht u
        change dist (p t) (p t) < 2 * e (grade j)
        rw [dist_self]
        exact mul_pos (by norm_num) (hepos (grade j))
  choose H hleft hright hbottom hcarrier htop hidentity hbound using hdata
  let L : Set J := {j | τ 0 ≤ d j} ∪ T
  have hL : L.Finite :=
    (RauzyN4.R148SmallExcursionHomotopyPasting.disjoint_intervals_long_finite
      l r hlt hdisj (τ 0) (hτpos 0)).union hT
  have hρbound : ∀ j, ∀ t ∈ Icc (l j) (r j), ∀ u,
      dist (H j (t, u)) (p t) < ρ := by
    intro j t ht u
    have he0 : e (grade j) ≤ e 0 := heanti (Nat.zero_le _)
    have hbase : 2 * e 0 < ρ := by
      change 2 * ((ρ / 3) * (1 / 2 : ℝ) ^ 0) < ρ
      rw [pow_zero, mul_one]
      linarith
    exact lt_of_lt_of_le (hbound j t ht u) (by linarith)
  have hsmall : ∀ ε > 0, ∃ s > 0, ∀ j, d j < s →
      ∀ t ∈ Icc (l j) (r j), ∀ u, dist (H j (t, u)) (p t) < ε := by
    intro ε hε
    have he2 : Tendsto (fun n => 2 * e n) atTop (𝓝 (0 : ℝ)) := by
      simpa only [mul_zero] using hezero.const_mul 2
    obtain ⟨n, hn⟩ := (he2.eventually (Iio_mem_nhds hε)).exists
    refine ⟨τ n, hτpos n, ?_⟩
    intro j hj t ht u
    have h0 : d j < τ 0 := lt_of_lt_of_le hj (hτanti (Nat.zero_le n))
    have hng : n ≤ grade j := (hgrade j h0).2 n hj
    have he : e (grade j) ≤ e n := heanti hng
    exact lt_of_lt_of_le (hbound j t ht u) (by linarith)
  refine ⟨H, τ 0, L, hτpos 0, rfl, hleft, hright, hbottom, hcarrier,
    hρbound, hsmall, hL, ?_, ?_⟩
  · intro j hj
    change ¬(τ 0 ≤ d j ∨ j ∈ T) at hj
    exact htop j ⟨lt_of_not_ge (fun h => hj (Or.inl h)),
      fun h => hj (Or.inr h)⟩
  · intro j hj
    change τ 0 ≤ d j ∨ j ∈ T at hj
    apply hidentity j
    rintro ⟨h0, hjT⟩
    rcases hj with hj | hj
    · exact (not_lt_of_ge hj) h0
    · exact hjT hj

private theorem arbitrary_endpoint_replacement
    {x y : stablePlane} (old : Finset GCell) (blocks : GCell)
    (hcontact : LocallyPathConnectedSpace ↥(oldUnion old ∩ globalCell blocks))
    (ρ : ℝ) (hρ : 0 < ρ) (p : Path x y)
    (hcover : ∀ t : I, p t ∈ oldUnion old ∪ globalCell blocks) :
    ∃ (J : Type) (l r : J → I) (L : Set J) (q : Path x y)
      (G : C(I × I, stablePlane)),
      (∀ j, l j < r j) ∧ L.Finite ∧
      (∀ t, G (t, 0) = p t) ∧ (∀ t, G (t, 1) = q t) ∧
      (∀ u, G (0, u) = x) ∧ (∀ u, G (1, u) = y) ∧
      (∀ z : I × I, G z ∈ oldUnion old ∪ globalCell blocks) ∧
      (∀ z : I × I, dist (G z) (p z.1) < ρ) ∧
      (∀ t, p t ∈ oldUnion old → ∀ u, G (t, u) = p t) ∧
      (∀ t ∈ Ioo (0 : I) 1,
        (∀ j, j ∈ L → t ∉ Ioo (l j) (r j)) → q t ∈ oldUnion old) ∧
      ∀ j, j ∈ L → ∀ t ∈ Icc (l j) (r j), q t ∈ globalCell blocks := by
  classical
  obtain ⟨J, l, r, T, hlt, hdisj, hoff, hcoverI, hwhole, hend, hT⟩ :=
    arbitrary_component_family old blocks p hcover
  obtain ⟨H, τ₀, L, hτ₀, hLeq, hleft, hright, hbottom, hcarrier,
      hρbound, hsmall, hL, htop, hidentity⟩ :=
    finite_cell_fixed_shrinking_strips old blocks hcontact ρ hρ
      p l r hlt hdisj T hT hend hwhole
  obtain ⟨q, F, hpiece, hbase⟩ :=
    RauzyN4.R148SmallExcursionHomotopyPasting.exists_endpoint_fixed_excursion_homotopy
      p l r hlt hdisj H hleft hright hbottom hsmall
  let G : C(I × I, stablePlane) :=
    ⟨fun z => F (z.2, z.1), F.continuous.comp (continuous_snd.prodMk continuous_fst)⟩
  have Gpiece (j : J) (t : I) (ht : t ∈ Ioo (l j) (r j)) (u : I) :
      G (t, u) = H j (t, u) := hpiece j t ht u
  have Gbase (t : I) (ht : ∀ j, t ∉ Ioo (l j) (r j)) (u : I) :
      G (t, u) = p t := hbase t ht u
  have GfixedOld (t : I) (ht : p t ∈ oldUnion old) (u : I) :
      G (t, u) = p t := by
    apply Gbase t _ u
    intro j hj
    exact hoff j t hj ht
  have Gcarrier (z : I × I) : G z ∈ oldUnion old ∪ globalCell blocks := by
    change G (z.1, z.2) ∈ oldUnion old ∪ globalCell blocks
    by_cases hz : ∃ j : J, z.1 ∈ Ioo (l j) (r j)
    · obtain ⟨j, hj⟩ := hz
      rw [Gpiece j z.1 hj z.2]
      exact Or.inr (hcarrier j z.1 ⟨hj.1.le, hj.2.le⟩ z.2)
    · rw [Gbase z.1 (fun j hj => hz ⟨j, hj⟩) z.2]
      exact hcover z.1
  have Gclose (z : I × I) : dist (G z) (p z.1) < ρ := by
    change dist (G (z.1, z.2)) (p z.1) < ρ
    by_cases hz : ∃ j : J, z.1 ∈ Ioo (l j) (r j)
    · obtain ⟨j, hj⟩ := hz
      rw [Gpiece j z.1 hj z.2]
      exact hρbound j z.1 ⟨hj.1.le, hj.2.le⟩ z.2
    · rw [Gbase z.1 (fun j hj => hz ⟨j, hj⟩) z.2, dist_self]
      exact hρ
  have Gtop (t : I) (hi : t ∈ Ioo (0 : I) 1)
      (ht : ∀ j, j ∈ L → t ∉ Ioo (l j) (r j)) : q t ∈ oldUnion old := by
    change q.toContinuousMap t ∈ oldUnion old
    rw [← F.apply_one t]
    change G (t, 1) ∈ oldUnion old
    by_cases hz : ∃ j : J, t ∈ Ioo (l j) (r j)
    · obtain ⟨j, hj⟩ := hz
      have hjL : j ∉ L := fun hjL => ht j hjL hj
      rw [Gpiece j t hj 1]
      exact htop j hjL t ⟨hj.1.le, hj.2.le⟩
    · have hp : p t ∈ oldUnion old := by
        by_contra hp
        obtain ⟨j, hj⟩ := hcoverI t hi hp
        exact hz ⟨j, hj⟩
      rw [GfixedOld t hp 1]
      exact hp
  have Gcell (j : J) (u : I) (t : I) (ht : t ∈ Icc (l j) (r j)) :
      G (t, u) ∈ globalCell blocks := by
    have hcont : Continuous (fun t : I => G (t, u)) :=
      G.continuous.comp (continuous_id.prodMk continuous_const)
    have ho : Ioo (l j) (r j) ⊆ (fun t : I => G (t, u)) ⁻¹' globalCell blocks := by
      intro v hv
      change G (v, u) ∈ globalCell blocks
      rw [Gpiece j v hv u]
      exact hcarrier j v ⟨hv.1.le, hv.2.le⟩ u
    have hc := closure_minimal ho ((globalCell_closed blocks).preimage hcont)
    rw [closure_Ioo (ne_of_lt (hlt j))] at hc
    exact hc ht
  refine ⟨J, l, r, L, q, G, hlt, hL, ?_, ?_, ?_, ?_,
    Gcarrier, Gclose, GfixedOld, Gtop, ?_⟩
  · intro t
    exact F.apply_zero t
  · intro t
    exact F.apply_one t
  · intro u
    exact F.source u
  · intro u
    exact F.target u
  · intro j _ t ht
    change q.toContinuousMap t ∈ globalCell blocks
    rw [← F.apply_one t]
    exact Gcell j 1 t ht

private theorem finite_endpoint_partition (S : Finset I)
    (hzero : (0 : I) ∈ S) (hone : (1 : I) ∈ S) :
    ∃ (n : ℕ) (s : Fin (n + 2) → I),
      StrictMono s ∧ s 0 = 0 ∧ s (Fin.last (n + 1)) = 1 ∧
      range s = (S : Set I) := by
  classical
  have hne : (0 : I) ≠ 1 := by
    intro h
    exact (zero_ne_one : (0 : ℝ) ≠ 1) (congrArg Subtype.val h)
  have htwo : 2 ≤ S.card := by
    calc
      2 = ({0, 1} : Finset I).card := (Finset.card_pair hne).symm
      _ ≤ S.card := Finset.card_le_card (by
        intro t ht
        rcases Finset.mem_insert.mp ht with ht | ht
        · simpa only [ht] using hzero
        · have ht' : t = 1 := Finset.mem_singleton.mp ht
          simpa only [ht'] using hone)
  let n : ℕ := S.card - 2
  have hcard : S.card = n + 2 := (Nat.sub_add_cancel htwo).symm
  let e : Fin (n + 2) ↪o I := S.orderEmbOfFin hcard
  have hrange : range e = (S : Set I) := Finset.range_orderEmbOfFin S hcard
  have hzeroRange : (0 : I) ∈ range e := by
    rw [hrange]
    exact hzero
  have honeRange : (1 : I) ∈ range e := by
    rw [hrange]
    exact hone
  obtain ⟨kzero, hkzero⟩ := hzeroRange
  obtain ⟨kone, hkone⟩ := honeRange
  have ezero : e (0 : Fin (n + 2)) = 0 := by
    have hindex : (0 : Fin (n + 2)) ≤ kzero := Nat.zero_le _
    have h := e.strictMono.monotone hindex
    rw [hkzero] at h
    exact le_antisymm h unitInterval.nonneg'
  have eone : e (Fin.last (n + 1)) = 1 := by
    have hindex : kone ≤ Fin.last (n + 1) := by
      change (kone : ℕ) ≤ n + 1
      exact Nat.le_of_lt_succ kone.isLt
    have h := e.strictMono.monotone hindex
    rw [hkone] at h
    exact le_antisymm unitInterval.le_one' h
  exact ⟨n, e, e.strictMono, ezero, eone, hrange⟩

private theorem no_ordered_value_between {n : ℕ} (s : Fin (n + 2) → I)
    (hs : StrictMono s) (j : Fin (n + 1)) (k : Fin (n + 2)) :
    ¬(s j.castSucc < s k ∧ s k < s j.succ) := by
  rintro ⟨hleft, hright⟩
  have hkleft : j.castSucc < k := hs.lt_iff_lt.mp hleft
  have hkright : k < j.succ := hs.lt_iff_lt.mp hright
  change (j : ℕ) < (k : ℕ) at hkleft
  change (k : ℕ) < (j : ℕ) + 1 at hkright
  exact (not_lt_of_ge (Nat.succ_le_of_lt hkleft)) hkright

/- Unlike the both-endpoints-old interface, only interior parameters
need the outside-old assertion. Actual closedness recovers both endpoints
of each nontrivial adjacent interval. No terminal endpoint is discarded. -/
private theorem finite_interval_closed_segmentation_of_interior_outside
    {X J : Type*} [TopologicalSpace X] {x y : X}
    (P Ci : Set X) (hP : IsClosed P) (q : Path x y)
    (l r : J → I) (L : Set J) (hL : L.Finite)
    (hlong : ∀ j, j ∈ L → ∀ t ∈ Icc (l j) (r j), q t ∈ Ci)
    (hout : ∀ t ∈ Ioo (0 : I) 1,
      (∀ j, j ∈ L → t ∉ Ioo (l j) (r j)) → q t ∈ P) :
    ∃ (n : ℕ) (s : Fin (n + 2) → I),
      StrictMono s ∧ s 0 = 0 ∧ s (Fin.last (n + 1)) = 1 ∧
      ∀ j : Fin (n + 1),
        range (q.subpath (s j.castSucc) (s j.succ)) ⊆ P ∨
        range (q.subpath (s j.castSucc) (s j.succ)) ⊆ Ci := by
  classical
  let S : Finset I := {0, 1} ∪ hL.toFinset.image l ∪ hL.toFinset.image r
  have hzero : (0 : I) ∈ S := by simp [S]
  have hone : (1 : I) ∈ S := by simp [S]
  have hlS (j : J) (hj : j ∈ L) : l j ∈ S :=
    Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
      (Finset.mem_image.mpr ⟨j, hL.mem_toFinset.mpr hj, rfl⟩))))
  have hrS (j : J) (hj : j ∈ L) : r j ∈ S :=
    Finset.mem_union.mpr (Or.inr
      (Finset.mem_image.mpr ⟨j, hL.mem_toFinset.mpr hj, rfl⟩))
  obtain ⟨n, s, hs, hs0, hs1, hsrange⟩ := finite_endpoint_partition S hzero hone
  have hgap (j : Fin (n + 1)) (z : I) (hz : z ∈ S) :
      ¬(s j.castSucc < z ∧ z < s j.succ) := by
    have hzrange : z ∈ range s := by
      rw [hsrange]
      exact hz
    obtain ⟨k, rfl⟩ := hzrange
    exact no_ordered_value_between s hs j k
  refine ⟨n, s, hs, hs0, hs1, ?_⟩
  intro j
  have hab : s j.castSucc < s j.succ := hs j.castSucc_lt_succ
  by_cases htouch : ∃ k ∈ L, ∃ t ∈ Icc (s j.castSucc) (s j.succ),
      t ∈ Ioo (l k) (r k)
  · obtain ⟨k, hk, t, ht, ho⟩ := htouch
    have hla : l k ≤ s j.castSucc := by
      by_contra h
      have ha : s j.castSucc < l k := lt_of_not_ge h
      have hb : l k < s j.succ := lt_of_lt_of_le ho.1 ht.2
      exact hgap j (l k) (hlS k hk) ⟨ha, hb⟩
    have hbr : s j.succ ≤ r k := by
      by_contra h
      have ha : s j.castSucc < r k := lt_of_le_of_lt ht.1 ho.2
      have hb : r k < s j.succ := lt_of_not_ge h
      exact hgap j (r k) (hrS k hk) ⟨ha, hb⟩
    right
    rw [Path.range_subpath_of_le q _ _ hab.le]
    rintro z ⟨v, hv, rfl⟩
    exact hlong k hk v ⟨hla.trans hv.1, hv.2.trans hbr⟩
  · have hinside : Ioo (s j.castSucc) (s j.succ) ⊆ q ⁻¹' P := by
      intro t ht
      apply hout t ⟨lt_of_le_of_lt unitInterval.nonneg' ht.1,
        lt_of_lt_of_le ht.2 unitInterval.le_one'⟩
      intro k hk ho
      exact htouch ⟨k, hk, t, ⟨ht.1.le, ht.2.le⟩, ho⟩
    have hc := closure_minimal hinside (hP.preimage q.continuous)
    rw [closure_Ioo (ne_of_lt hab)] at hc
    left
    rw [Path.range_subpath_of_le q _ _ hab.le]
    rintro z ⟨t, ht, rfl⟩
    exact hc ht

/-- Arbitrary actual endpoints, including both terminal components and the
whole-path-in-new-cell case. The attachment's LPC is natural generic
geometry, not a component/strip/continuity/finite-partition certificate.
The entire square stays in the given open target, and every original old
parameter is fixed. All finite subpaths have complete range control. -/
theorem finite_stopping_cell_arbitrary_endpoint_open_region_segmentation
    (old : Finset GCell) (blocks : GCell)
    (hcontact : LocallyPathConnectedSpace
      ↥((⋃ b ∈ old, globalCell b) ∩ globalCell blocks))
    (U : Set stablePlane) (hU : IsOpen U)
    (x y : ↥((⋃ b ∈ old, globalCell b) ∪ globalCell blocks)) (γ : Path x y)
    (hγ : ∀ t : I, (γ t : stablePlane) ∈ U) :
    let P : Set stablePlane := ⋃ b ∈ old, globalCell b
    let p : Path (x : stablePlane) (y : stablePlane) := γ.map continuous_subtype_val
    ∃ ρ > 0, ∃ (q : Path (x : stablePlane) (y : stablePlane))
      (G : C(I × I, stablePlane)) (n : ℕ) (s : Fin (n + 2) → I),
      StrictMono s ∧ s 0 = 0 ∧ s (Fin.last (n + 1)) = 1 ∧
      (∀ j : Fin (n + 1),
        range (q.subpath (s j.castSucc) (s j.succ)) ⊆ P ∩ U ∨
        range (q.subpath (s j.castSucc) (s j.succ)) ⊆ globalCell blocks ∩ U) ∧
      (∀ t, G (t, 0) = p t) ∧ (∀ t, G (t, 1) = q t) ∧
      (∀ u, G (0, u) = (x : stablePlane)) ∧
      (∀ u, G (1, u) = (y : stablePlane)) ∧
      (∀ z : I × I, G z ∈ (P ∪ globalCell blocks) ∩ U) ∧
      (∀ z : I × I, dist (G z) (p z.1) < ρ) ∧
      ∀ t, p t ∈ P → ∀ u, G (t, u) = p t := by
  classical
  dsimp only
  let P : Set stablePlane := oldUnion old
  let p : Path (x : stablePlane) (y : stablePlane) := γ.map continuous_subtype_val
  have hcover (t : I) : p t ∈ P ∪ globalCell blocks := (γ t).property
  have hc : IsCompact (range p) := isCompact_range p.continuous
  have hcoverU : range p ⊆ ⋃ _ : Unit, U := by
    rintro z ⟨t, rfl⟩
    exact mem_iUnion.mpr ⟨(), hγ t⟩
  obtain ⟨ρ, hρ, hballs⟩ := lebesgue_number_lemma_of_metric
    (c := fun _ : Unit => U) hc (fun _ => hU) hcoverU
  obtain ⟨J, l, r, L, q, G, hlt, hL, hbottom, htop, hleft, hright,
      hcarrier, hclose, hfixed, hout, hlong⟩ :=
    arbitrary_endpoint_replacement old blocks hcontact ρ hρ p hcover
  have hGU (z : I × I) : G z ∈ U := by
    obtain ⟨_, hz⟩ := hballs (p z.1) ⟨z.1, rfl⟩
    exact hz (Metric.mem_ball.mpr (hclose z))
  have hqU (t : I) : q t ∈ U := by
    rw [← htop t]
    exact hGU (t, 1)
  obtain ⟨n, s, hs, hs0, hs1, hsegments⟩ :=
    finite_interval_closed_segmentation_of_interior_outside P (globalCell blocks)
      (oldUnion_closed old) q l r L hL hlong hout
  refine ⟨ρ, hρ, q, G, n, s, hs, hs0, hs1, ?_,
    hbottom, htop, hleft, hright, ?_, hclose, hfixed⟩
  · intro j
    have hsubU : range (q.subpath (s j.castSucc) (s j.succ)) ⊆ U := by
      rw [Path.range_subpath_of_le q _ _ (hs j.castSucc_lt_succ).le]
      rintro z ⟨t, _, rfl⟩
      exact hqU t
    rcases hsegments j with hP | hCi
    · exact Or.inl (fun z hz => ⟨hP hz, hsubU hz⟩)
    · exact Or.inr (fun z hz => ⟨hCi hz, hsubU hz⟩)
  · intro z
    exact ⟨hcarrier z, hGU z⟩
end RauzyN4.GlobalArbitraryEndpointSegmentation

end
end GlobalUnitArbitrary

section GlobalUnitSingle

/-!
UNCOMPILED_SPECIALIST_CANDIDATE

Finite SINGLE complete-cell segmentation of arbitrary-endpoint paths in
actual finite original stopping families. The whole attachment LPC is
derived from the all-threshold actual pair theorem. FI supplies actual
two-carrier replacements; finite induction replaces every old segment.
All finite path and homotopy concatenations are made inside the literal
carrier intersected with the given open U.

An internal finite binary word stores actual paths and whole-cell ranges.
Its genuine closed leaf intervals are sorted to obtain a strictly increasing
finite partition of the entire top path. No final path, homotopy, partition,
LPC, classifier, or geometric certificate is supplied by a public caller.
Native verification is exclusively owned by the root agent.
-/

noncomputable section
open Set Filter Topology
open scoped Classical unitInterval

namespace RauzyN4.GlobalSingleCellSegmentation
open GlobalPairEmbedding GlobalCellControl

open OriginalStopping R148ActualCofinalStoppingCores
open GlobalArbitraryEndpointSegmentation
open R148AllStoppingPairModelsLPC

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

private def carrier (S : Finset GCell) : Set stablePlane :=
  ⋃ b ∈ S, globalCell b

private theorem carrier_insert (b : GCell) (S : Finset GCell) :
    carrier (insert b S) = carrier S ∪ globalCell b := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp hx
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact Or.inr hxc
    · exact Or.inl (mem_iUnion₂.mpr ⟨c, hc, hxc⟩)
  · rintro (hx | hx)
    · obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨c, Finset.mem_insert_of_mem hc, hxc⟩
    · exact mem_iUnion₂.mpr ⟨b, Finset.mem_insert_self _ _, hx⟩

private theorem carrier_mono {S T : Finset GCell} (hST : S ⊆ T) :
    carrier S ⊆ carrier T := by
  intro x hx
  obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨b, hST hb, hxb⟩

private theorem finite_compact_union_locallyPathConnected
    {X : Type*} {ι : Type*} [TopologicalSpace X] [T2Space X] [Finite ι]
    (C : ι → Set X) (hc : ∀ i, IsCompact (C i))
    (hl : ∀ i, LocallyPathConnectedSpace ↥(C i)) :
    LocallyPathConnectedSpace ↥(⋃ i, C i) := by
  classical
  letI : ∀ i, CompactSpace ↥(C i) :=
    fun i => isCompact_iff_compactSpace.mp (hc i)
  letI : ∀ i, LocallyPathConnectedSpace ↥(C i) := hl
  let f : (Σ i, ↥(C i)) → ↥(⋃ i, C i) :=
    fun z => ⟨z.2.val, mem_iUnion.mpr ⟨z.1, z.2.property⟩⟩
  have hv : Continuous (fun z : Σ i, ↥(C i) => z.2.val) :=
    continuous_sigma fun _ => continuous_subtype_val
  have hf : Continuous f := hv.subtype_mk _
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨i, hi⟩ := mem_iUnion.mp x.property
    exact ⟨⟨i, ⟨x.val, hi⟩⟩, rfl⟩
  exact (Topology.IsQuotientMap.of_surjective_continuous hs hf).locallyPathConnectedSpace

private theorem actual_attachment_locallyPathConnected
    (q : ℕ) (S : Finset GCell) (newCell : GCell)
    (hS : ∀ b ∈ S, GlobalStops q b) (hn : GlobalStops q newCell) :
    LocallyPathConnectedSpace ↥(carrier S ∩ globalCell newCell) := by
  classical
  let C : {b : GCell // b ∈ S} → Set stablePlane :=
    fun b => globalCell b.val ∩ globalCell newCell
  have he : carrier S ∩ globalCell newCell = ⋃ b : {b : GCell // b ∈ S}, C b := by
    ext x
    constructor
    · rintro ⟨hx, hn⟩
      obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion.mpr ⟨⟨b, hb⟩, hxb, hn⟩
    · intro hx
      obtain ⟨b, hb⟩ := mem_iUnion.mp hx
      exact ⟨mem_iUnion₂.mpr ⟨b.val, b.property, hb.1⟩, hb.2⟩
  have hgeometry (b : {b : GCell // b ∈ S}) :
      IsCompact (C b) ∧ LocallyPathConnectedSpace ↥(C b) :=
    global_pair_compact_lpc q b.val newCell
      (hS b.val b.property) hn
  rw [he]
  exact finite_compact_union_locallyPathConnected C
    (fun b => (hgeometry b).1) (fun b => (hgeometry b).2)

/-! A finite word of actual paths, rather than an abstract incidence walk. -/
private inductive CellWord (S : Finset GCell) (U : Set stablePlane) :
    stablePlane → stablePlane → Type
  | atom {x y : stablePlane} (b : GCell) (hb : b ∈ S) (p : Path x y)
      (hp : ∀ t : I, p t ∈ globalCell b ∩ U) : CellWord S U x y
  | append {x y z : stablePlane} (p : CellWord S U x y)
      (q : CellWord S U y z) : CellWord S U x z

namespace CellWord

variable {S T : Finset GCell} {U : Set stablePlane} {x y z : stablePlane}

private def toPath : {x y : stablePlane} → CellWord S U x y → Path x y
  | _, _, .atom _ _ p _ => p
  | _, _, .append p q => p.toPath.trans q.toPath

private def mono (hST : S ⊆ T) :
    {x y : stablePlane} → CellWord S U x y → CellWord T U x y
  | _, _, .atom b hb p hp => .atom b (hST hb) p hp
  | _, _, .append p q => .append (p.mono hST) (q.mono hST)

private theorem mono_toPath (w : CellWord S U x y) (hST : S ⊆ T) :
    (w.mono hST).toPath = w.toPath := by
  induction w with
  | atom => rfl
  | @append a b c p q hp hq => simp only [mono, toPath, hp, hq]

private def cast (w : CellWord S U x y) {x' y' : stablePlane}
    (hx : x' = x) (hy : y' = y) : CellWord S U x' y' := by
  subst x'
  subst y'
  exact w

private theorem cast_toPath (w : CellWord S U x y) {x' y' : stablePlane}
    (hx : x' = x) (hy : y' = y) :
    (w.cast hx hy).toPath = w.toPath.cast hx hy := by
  subst x'
  subst y'
  rfl

private def Leaves : {x y : stablePlane} → CellWord S U x y → Type
  | _, _, .atom _ _ _ _ => Unit
  | _, _, .append p q => p.Leaves ⊕ q.Leaves

private instance leavesFintype (w : CellWord S U x y) : Fintype w.Leaves := by
  induction w with
  | atom =>
      change Fintype Unit
      infer_instance
  | @append a b c p q hp hq =>
      change Fintype (p.Leaves ⊕ q.Leaves)
      letI : Fintype p.Leaves := hp
      letI : Fintype q.Leaves := hq
      infer_instance

private def leftHalf (t : I) : I :=
  ⟨(t : ℝ) / 2, by
    have h0 : (0 : ℝ) ≤ (t : ℝ) := t.property.1
    have h1 : (t : ℝ) ≤ 1 := t.property.2
    constructor <;> linarith⟩

private def rightHalf (t : I) : I :=
  ⟨((t : ℝ) + 1) / 2, by
    have h0 : (0 : ℝ) ≤ (t : ℝ) := t.property.1
    have h1 : (t : ℝ) ≤ 1 := t.property.2
    constructor <;> linarith⟩

private def doubleLeft (t : I) (ht : (t : ℝ) ≤ 1 / 2) : I :=
  ⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.property.1, ht⟩⟩

private def doubleRight (t : I) (ht : 1 / 2 ≤ (t : ℝ)) : I :=
  ⟨2 * (t : ℝ) - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨ht, t.property.2⟩⟩

private def left :
    {x y : stablePlane} → (w : CellWord S U x y) → w.Leaves → I
  | _, _, .atom _ _ _ _ => fun _ => 0
  | _, _, .append p q =>
      (Sum.elim
        (fun k : p.Leaves => leftHalf (p.left k))
        (fun k : q.Leaves => rightHalf (q.left k)) : (p.Leaves ⊕ q.Leaves) → I)

private def right :
    {x y : stablePlane} → (w : CellWord S U x y) → w.Leaves → I
  | _, _, .atom _ _ _ _ => fun _ => 1
  | _, _, .append p q =>
      (Sum.elim
        (fun k : p.Leaves => leftHalf (p.right k))
        (fun k : q.Leaves => rightHalf (q.right k)) : (p.Leaves ⊕ q.Leaves) → I)

private def owner :
    {x y : stablePlane} → (w : CellWord S U x y) → w.Leaves → GCell
  | _, _, .atom b _ _ _ => fun _ => b
  | _, _, .append p q =>
      (Sum.elim
        (fun k : p.Leaves => p.owner k)
        (fun k : q.Leaves => q.owner k) : (p.Leaves ⊕ q.Leaves) → GCell)

private theorem owner_mem (w : CellWord S U x y) :
    ∀ k : w.Leaves, w.owner k ∈ S := by
  induction w with
  | @atom a b c hc p hp =>
      intro k
      change c ∈ S
      exact hc
  | @append a b c p q hp hq =>
      intro k
      change p.Leaves ⊕ q.Leaves at k
      cases k with
      | inl k =>
          change p.owner k ∈ S
          exact hp k
      | inr k =>
          change q.owner k ∈ S
          exact hq k

private theorem closed_intervals_cover (w : CellWord S U x y) :
    ∀ t : I, ∃ k : w.Leaves, t ∈ Icc (w.left k) (w.right k) := by
  induction w with
  | @atom a b c hc p hp =>
      intro t
      refine ⟨(), ?_⟩
      change (0 : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ 1
      exact ⟨t.property.1, t.property.2⟩
  | @append a b c p q hp hq =>
      intro t
      by_cases ht : (t : ℝ) ≤ 1 / 2
      · obtain ⟨k, hk⟩ := hp (doubleLeft t ht)
        refine ⟨Sum.inl k, ?_⟩
        change (p.left k : ℝ) / 2 ≤ (t : ℝ) ∧ (t : ℝ) ≤ (p.right k : ℝ) / 2
        change (p.left k : ℝ) ≤ 2 * (t : ℝ) ∧ 2 * (t : ℝ) ≤ (p.right k : ℝ) at hk
        constructor <;> linarith [hk.1, hk.2]
      · obtain ⟨k, hk⟩ := hq (doubleRight t (not_le.mp ht).le)
        refine ⟨Sum.inr k, ?_⟩
        change ((q.left k : ℝ) + 1) / 2 ≤ (t : ℝ) ∧
          (t : ℝ) ≤ ((q.right k : ℝ) + 1) / 2
        change (q.left k : ℝ) ≤ 2 * (t : ℝ) - 1 ∧
          2 * (t : ℝ) - 1 ≤ (q.right k : ℝ) at hk
        constructor <;> linarith [hk.1, hk.2]

private theorem closed_interval_values (w : CellWord S U x y) :
    ∀ k : w.Leaves, ∀ t ∈ Icc (w.left k) (w.right k),
      w.toPath t ∈ globalCell (w.owner k) ∩ U := by
  induction w with
  | @atom a b c hc p hp =>
      intro k t ht
      change p t ∈ globalCell c ∩ U
      exact hp t
  | @append a b c p q hp hq =>
      intro k
      change p.Leaves ⊕ q.Leaves at k
      cases k with
      | inl k =>
          intro t ht
          change (p.left k : ℝ) / 2 ≤ (t : ℝ) ∧
            (t : ℝ) ≤ (p.right k : ℝ) / 2 at ht
          change (p.toPath.trans q.toPath) t ∈ globalCell (p.owner k) ∩ U
          have hhalf : (t : ℝ) ≤ 1 / 2 := by
            have htr : (t : ℝ) ≤ (p.right k : ℝ) / 2 := ht.2
            have hr := (p.right k).property.2
            linarith
          let v : I := doubleLeft t hhalf
          have hv : v ∈ Icc (p.left k) (p.right k) := by
            change (p.left k : ℝ) ≤ 2 * (t : ℝ) ∧
              2 * (t : ℝ) ≤ (p.right k : ℝ)
            constructor <;> linarith [ht.1, ht.2]
          have he : (p.toPath.trans q.toPath) t = p.toPath v := by
            calc
              (p.toPath.trans q.toPath) t =
                  (p.toPath.trans q.toPath).extend (t : ℝ) :=
                (Path.extend_extends' (p.toPath.trans q.toPath) t).symm
              _ = p.toPath.extend (2 * (t : ℝ)) :=
                Path.extend_trans_of_le_half p.toPath q.toPath hhalf
              _ = p.toPath v := Path.extend_extends' p.toPath v
          rw [he]
          exact hp k v hv
      | inr k =>
          intro t ht
          change ((q.left k : ℝ) + 1) / 2 ≤ (t : ℝ) ∧
            (t : ℝ) ≤ ((q.right k : ℝ) + 1) / 2 at ht
          change (p.toPath.trans q.toPath) t ∈ globalCell (q.owner k) ∩ U
          have hhalf : 1 / 2 ≤ (t : ℝ) := by
            have htl : ((q.left k : ℝ) + 1) / 2 ≤ (t : ℝ) := ht.1
            have hl := (q.left k).property.1
            linarith
          let v : I := doubleRight t hhalf
          have hv : v ∈ Icc (q.left k) (q.right k) := by
            change (q.left k : ℝ) ≤ 2 * (t : ℝ) - 1 ∧
              2 * (t : ℝ) - 1 ≤ (q.right k : ℝ)
            constructor <;> linarith [ht.1, ht.2]
          have he : (p.toPath.trans q.toPath) t = q.toPath v := by
            calc
              (p.toPath.trans q.toPath) t =
                  (p.toPath.trans q.toPath).extend (t : ℝ) :=
                (Path.extend_extends' (p.toPath.trans q.toPath) t).symm
              _ = q.toPath.extend (2 * (t : ℝ) - 1) :=
                Path.extend_trans_of_half_le p.toPath q.toPath hhalf
              _ = q.toPath v := Path.extend_extends' q.toPath v
          rw [he]
          exact hq k v hv

end CellWord

/-! The sorting facts below are the already accepted FI finite-order proof,
copied locally because FI's versions are private. They are not hypotheses. -/
private theorem finite_endpoint_partition (E : Finset I)
    (hzero : (0 : I) ∈ E) (hone : (1 : I) ∈ E) :
    ∃ (n : ℕ) (s : Fin (n + 2) → I),
      StrictMono s ∧ s 0 = 0 ∧ s (Fin.last (n + 1)) = 1 ∧
      range s = (E : Set I) := by
  classical
  have hne : (0 : I) ≠ 1 := by
    intro h
    exact (zero_ne_one : (0 : ℝ) ≠ 1) (congrArg Subtype.val h)
  have htwo : 2 ≤ E.card := by
    calc
      2 = ({0, 1} : Finset I).card := (Finset.card_pair hne).symm
      _ ≤ E.card := Finset.card_le_card (by
        intro t ht
        rcases Finset.mem_insert.mp ht with ht | ht
        · simpa only [ht] using hzero
        · have ht' : t = 1 := Finset.mem_singleton.mp ht
          simpa only [ht'] using hone)
  let n : ℕ := E.card - 2
  have hcard : E.card = n + 2 := (Nat.sub_add_cancel htwo).symm
  let e : Fin (n + 2) ↪o I := E.orderEmbOfFin hcard
  have hrange : range e = (E : Set I) := Finset.range_orderEmbOfFin E hcard
  have hzeroRange : (0 : I) ∈ range e := by rw [hrange]; exact hzero
  have honeRange : (1 : I) ∈ range e := by rw [hrange]; exact hone
  obtain ⟨kzero, hkzero⟩ := hzeroRange
  obtain ⟨kone, hkone⟩ := honeRange
  have ezero : e (0 : Fin (n + 2)) = 0 := by
    have hindex : (0 : Fin (n + 2)) ≤ kzero := Nat.zero_le _
    have h := e.strictMono.monotone hindex
    rw [hkzero] at h
    exact le_antisymm h unitInterval.nonneg'
  have eone : e (Fin.last (n + 1)) = 1 := by
    have hindex : kone ≤ Fin.last (n + 1) := by
      change (kone : ℕ) ≤ n + 1
      exact Nat.le_of_lt_succ kone.isLt
    have h := e.strictMono.monotone hindex
    rw [hkone] at h
    exact le_antisymm unitInterval.le_one' h
  exact ⟨n, e, e.strictMono, ezero, eone, hrange⟩

private theorem no_ordered_value_between {n : ℕ} (s : Fin (n + 2) → I)
    (hs : StrictMono s) (j : Fin (n + 1)) (k : Fin (n + 2)) :
    ¬(s j.castSucc < s k ∧ s k < s j.succ) := by
  rintro ⟨hleft, hright⟩
  have hkleft : j.castSucc < k := hs.lt_iff_lt.mp hleft
  have hkright : k < j.succ := hs.lt_iff_lt.mp hright
  change (j : ℕ) < (k : ℕ) at hkleft
  change (k : ℕ) < (j : ℕ) + 1 at hkright
  exact (not_lt_of_ge (Nat.succ_le_of_lt hkleft)) hkright

private theorem word_partition {S : Finset GCell} {U : Set stablePlane}
    {x y : stablePlane} (w : CellWord S U x y) :
    ∃ (n : ℕ) (s : Fin (n + 2) → I),
      StrictMono s ∧ s 0 = 0 ∧ s (Fin.last (n + 1)) = 1 ∧
      ∀ j : Fin (n + 1), ∃ b ∈ S,
        range (w.toPath.subpath (s j.castSucc) (s j.succ)) ⊆ globalCell b ∩ U := by
  classical
  let E : Finset I := insert 0 (insert 1
    ((Finset.univ.image w.left) ∪ (Finset.univ.image w.right)))
  have hleftE (k : w.Leaves) : w.left k ∈ E := by
    apply Finset.mem_insert_of_mem
    apply Finset.mem_insert_of_mem
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  have hrightE (k : w.Leaves) : w.right k ∈ E := by
    apply Finset.mem_insert_of_mem
    apply Finset.mem_insert_of_mem
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  obtain ⟨n, s, hs, hs0, hs1, hsrange⟩ :=
    finite_endpoint_partition E (by simp [E]) (by simp [E])
  refine ⟨n, s, hs, hs0, hs1, ?_⟩
  intro j
  have hlt : s j.castSucc < s j.succ := hs j.castSucc_lt_succ
  let t : I := ⟨((s j.castSucc : ℝ) + (s j.succ : ℝ)) / 2, by
    constructor
    · have ha := (s j.castSucc).property.1
      have hb := (s j.succ).property.1
      linarith
    · have ha := (s j.castSucc).property.2
      have hb := (s j.succ).property.2
      linarith⟩
  have ht : s j.castSucc < t ∧ t < s j.succ := by
    have hlt' : (s j.castSucc : ℝ) < (s j.succ : ℝ) := hlt
    change (s j.castSucc : ℝ) < ((s j.castSucc : ℝ) + (s j.succ : ℝ)) / 2 ∧
      ((s j.castSucc : ℝ) + (s j.succ : ℝ)) / 2 < (s j.succ : ℝ)
    constructor <;> linarith
  obtain ⟨k, hk⟩ := w.closed_intervals_cover t
  have hno (u : I) (hu : u ∈ E) :
      ¬(s j.castSucc < u ∧ u < s j.succ) := by
    have hurange : u ∈ range s := by rw [hsrange]; exact hu
    obtain ⟨v, rfl⟩ := hurange
    exact no_ordered_value_between s hs j v
  have hl : w.left k ≤ s j.castSucc := by
    by_contra h
    exact hno (w.left k) (hleftE k)
      ⟨not_le.mp h, hk.1.trans_lt ht.2⟩
  have hr : s j.succ ≤ w.right k := by
    by_contra h
    exact hno (w.right k) (hrightE k)
      ⟨ht.1.trans_le hk.2, not_le.mp h⟩
  refine ⟨w.owner k, w.owner_mem k, ?_⟩
  rw [Path.range_subpath_of_le _ _ _ hlt.le]
  rintro z ⟨v, hv, rfl⟩
  exact w.closed_interval_values k v ⟨hl.trans hv.1, hv.2.trans hr⟩

/-! Paths/homotopies are lifted before concatenation, so all finite
reparametrizations and concatenation homotopies stay in the literal carrier. -/
private def liftPath {K : Set stablePlane} {x y : stablePlane}
    (p : Path x y) (hx : x ∈ K) (hy : y ∈ K) (hp : ∀ t : I, p t ∈ K) :
    Path (⟨x, hx⟩ : K) ⟨y, hy⟩ where
  toFun t := ⟨p t, hp t⟩
  continuous_toFun := p.continuous.subtype_mk _
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

private def liftTarget {K : Set stablePlane} {x y : K} (p : Path x y)
    (q : Path (x : stablePlane) (y : stablePlane))
    (H : (p.map continuous_subtype_val).Homotopy q)
    (hH : ∀ z : I × I, H z ∈ K) : Path x y where
  toFun t := ⟨q t, by
    have ht := hH (1, t)
    rw [H.apply_one] at ht
    exact ht⟩
  continuous_toFun := q.continuous.subtype_mk _
  source' := Subtype.ext q.source
  target' := Subtype.ext q.target

private def liftHomotopy {K : Set stablePlane} {x y : K} (p : Path x y)
    (q : Path (x : stablePlane) (y : stablePlane))
    (H : (p.map continuous_subtype_val).Homotopy q)
    (hH : ∀ z : I × I, H z ∈ K) :
    p.Homotopy (liftTarget p q H hH) where
  toFun z := ⟨H z, hH z⟩
  continuous_toFun := H.continuous.subtype_mk _
  map_zero_left t := Subtype.ext (H.apply_zero t)
  map_one_left t := Subtype.ext (H.apply_one t)
  prop' u t ht := Subtype.ext (H.prop' u t ht)

private structure SegmentDatum (S : Finset GCell) (U K : Set stablePlane)
    {x y : K} (p : Path x y) where
  word : CellWord S U (x : stablePlane) (y : stablePlane)
  top : Path x y
  homotopy : p.Homotopy top
  top_eq_word : top.map continuous_subtype_val = word.toPath

private def concatWord {S : Finset GCell} {U : Set stablePlane} {n : ℕ}
    (v : Fin (n + 1) → stablePlane)
    (W : (j : Fin n) → CellWord S U (v j.castSucc) (v j.succ))
    (seed : CellWord S U (v 0) (v 0)) : CellWord S U (v 0) (v (Fin.last n)) :=
  Fin.dfoldl n (fun j => CellWord S U (v 0) (v j))
    (fun j w => .append w (W j)) seed

private theorem concatWord_succ {S : Finset GCell} {U : Set stablePlane} {n : ℕ}
    (v : Fin (n + 2) → stablePlane)
    (W : (j : Fin (n + 1)) → CellWord S U (v j.castSucc) (v j.succ))
    (seed : CellWord S U (v 0) (v 0)) :
    concatWord v W seed =
      .append (concatWord (v ∘ Fin.castSucc) (fun j => W j.castSucc) seed)
        (W (Fin.last n)) := by
  rw [concatWord, Fin.dfoldl_succ_last]
  rfl

private theorem concatWord_toPath {S : Finset GCell} {U : Set stablePlane} {n : ℕ}
    (v : Fin (n + 1) → stablePlane)
    (W : (j : Fin n) → CellWord S U (v j.castSucc) (v j.succ))
    (seed : CellWord S U (v 0) (v 0)) (hseed : seed.toPath = Path.refl (v 0)) :
    (concatWord v W seed).toPath = Path.concat v (fun j => (W j).toPath) := by
  induction n with
  | zero =>
      rw [concatWord, Fin.dfoldl_zero, Path.concat_zero]
      exact hseed
  | succ n ih =>
      rw [concatWord_succ (v := v) (W := W) (seed := seed),
        CellWord.toPath, Path.concat_succ]
      let seed' : CellWord S U ((v ∘ Fin.castSucc) 0) ((v ∘ Fin.castSucc) 0) :=
        by simpa only [Function.comp_apply, Fin.castSucc_zero] using seed
      have hseed' :
          seed'.toPath = Path.refl ((v ∘ Fin.castSucc) 0) := by
        simpa only [seed', id_eq, Function.comp_apply, Fin.castSucc_zero] using hseed
      have hi := ih (v ∘ Fin.castSucc) (fun j => W j.castSucc)
        seed'
        hseed'
      simpa only [seed', id_eq, Function.comp_apply, Function.comp_def,
        Fin.castSucc_zero, Fin.succ_last] using
        congrArg (fun r => r.trans ((W (Fin.last n)).toPath)) hi

private theorem concat_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {n : ℕ} (v : Fin (n + 1) → X)
    (P : (j : Fin n) → Path (v j.castSucc) (v j.succ))
    {f : X → Y} (hf : Continuous f) :
    (Path.concat v P).map hf =
      Path.concat (f ∘ v) (fun j => (P j).map hf) := by
  induction n with
  | zero => rw [Path.concat_zero, Path.concat_zero]; rfl
  | succ n ih =>
      rw [Path.concat_succ, Path.map_trans, Path.concat_succ]
      have hi := ih (v ∘ Fin.castSucc) (fun j => P j.castSucc)
      simpa only [Function.comp_apply, Function.comp_def] using
        congrArg (fun r => r.trans ((P (Fin.last n)).map hf)) hi

/-! Actual finite-family induction. The induction hypothesis is applied to
whole old subpaths, and every resulting homotopy is lifted to the full union
intersected with U before its finite concatenation. -/
private theorem family_word_replacement (level : ℕ)
    (U : Set stablePlane) (hU : IsOpen U) :
    ∀ S : Finset GCell, (∀ b ∈ S, GlobalStops level b) →
      ∀ {x y : stablePlane} (p : Path x y),
        (∀ t : I, p t ∈ carrier S ∩ U) →
        ∃ w : CellWord S U x y, ∃ H : p.Homotopy w.toPath,
          ∀ z : I × I, H z ∈ carrier S ∩ U := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
      intro _ x y p hp
      have ht := (hp 0).1
      exfalso
      simpa [carrier] using ht
  | @insert b S hnot ih =>
      intro hS x y p hp
      have hS' : ∀ c ∈ S, GlobalStops level c :=
        fun c hc => hS c (Finset.mem_insert_of_mem hc)
      have hb : GlobalStops level b := hS b (Finset.mem_insert_self _ _)
      have hcontact := actual_attachment_locallyPathConnected level S b hS' hb
      have hcontact' :
          LocallyPathConnectedSpace
            ↥((⋃ c ∈ S, globalCell c) ∩ globalCell b) := by
        simpa [carrier] using hcontact
      have hxX : x ∈ (⋃ c ∈ S, globalCell c) ∪ globalCell b := by
        have ht := (hp 0).1
        rw [p.source, carrier_insert] at ht
        simpa [carrier] using ht
      have hyX : y ∈ (⋃ c ∈ S, globalCell c) ∪ globalCell b := by
        have ht := (hp 1).1
        rw [p.target, carrier_insert] at ht
        simpa [carrier] using ht
      have hpX (t : I) :
          p t ∈ (⋃ c ∈ S, globalCell c) ∪ globalCell b := by
        have ht := (hp t).1
        rw [carrier_insert] at ht
        simpa [carrier] using ht
      let pX : Path
          (⟨x, hxX⟩ : ↥((⋃ c ∈ S, globalCell c) ∪ globalCell b))
          ⟨y, hyX⟩ :=
        liftPath p hxX hyX hpX
      obtain ⟨ρ, hρ, q, G, n, s, hs, hs0, hs1, hsegments,
        hbottom, htop, hleft, hright, hGU, hclose, hfixed⟩ :=
        finite_stopping_cell_arbitrary_endpoint_open_region_segmentation
          S b hcontact' U hU ⟨x, hxX⟩ ⟨y, hyX⟩ pX (fun t => (hp t).2)
      let K : Set stablePlane := carrier (insert b S) ∩ U
      have hxK : x ∈ K := by
        have ht := hp 0
        rw [p.source] at ht
        exact ht
      have hyK : y ∈ K := by
        have ht := hp 1
        rw [p.target] at ht
        exact ht
      have hGK (z : I × I) : G z ∈ K := by
        change G z ∈ carrier (insert b S) ∩ U
        rw [carrier_insert]
        simpa [carrier] using hGU z
      have hqK (t : I) : q t ∈ K := by
        have ht := hGK (t, 1)
        rw [htop t] at ht
        exact ht
      let xp : K := ⟨x, hxK⟩
      let yp : K := ⟨y, hyK⟩
      let pY : Path xp yp := liftPath p hxK hyK hp
      let qY : Path xp yp := liftPath q hxK hyK hqK
      let FY : pY.Homotopy qY := {
        toFun := fun z => ⟨G (z.2, z.1), hGK (z.2, z.1)⟩
        continuous_toFun :=
          (G.continuous.comp (continuous_snd.prodMk continuous_fst)).subtype_mk _
        map_zero_left := fun t => Subtype.ext (hbottom t)
        map_one_left := fun t => Subtype.ext (htop t)
        prop' := by
          intro u t ht
          rcases ht with ht | ht
          · subst t
            apply Subtype.ext
            exact (hleft u).trans p.source.symm
          · have ht' : t = 1 := mem_singleton_iff.mp ht
            subst t
            apply Subtype.ext
            exact (hright u).trans p.target.symm }
      let v : Fin (n + 2) → K := fun j => qY (s j)
      let P : (j : Fin (n + 1)) → Path (v j.castSucc) (v j.succ) :=
        fun j => qY.subpath (s j.castSucc) (s j.succ)
      have hdatum (j : Fin (n + 1)) :
          Nonempty (SegmentDatum (insert b S) U K (P j)) := by
        let pseg : Path ((v j.castSucc : K) : stablePlane)
            ((v j.succ : K) : stablePlane) :=
          q.subpath (s j.castSucc) (s j.succ)
        have he : pseg = (P j).map continuous_subtype_val := by
          apply Path.ext
          funext t
          rfl
        rcases hsegments j with hP | hCi
        · have hpseg (t : I) : pseg t ∈ carrier S ∩ U :=
            hP ⟨t, rfl⟩
          obtain ⟨w, H, hH⟩ := ih hS' pseg hpseg
          let w' : CellWord (insert b S) U
              ((v j.castSucc : K) : stablePlane) ((v j.succ : K) : stablePlane) :=
            w.mono (Finset.subset_insert b S)
          have hw : w'.toPath = w.toPath := w.mono_toPath (Finset.subset_insert b S)
          let H' : ((P j).map continuous_subtype_val).Homotopy w'.toPath :=
            H.cast he hw.symm
          have hH' (z : I × I) : H' z ∈ K := by
            have hz := hH z
            exact ⟨carrier_mono (Finset.subset_insert b S) hz.1, hz.2⟩
          refine ⟨{
            word := w'
            top := liftTarget (P j) w'.toPath H' hH'
            homotopy := liftHomotopy (P j) w'.toPath H' hH'
            top_eq_word := ?_ }⟩
          apply Path.ext
          funext t
          rfl
        · let w' : CellWord (insert b S) U
              ((v j.castSucc : K) : stablePlane) ((v j.succ : K) : stablePlane) :=
            .atom b (Finset.mem_insert_self _ _) pseg (fun t => hCi ⟨t, rfl⟩)
          have hw' : w'.toPath = pseg := by
            rfl
          have htop' : ((P j).map continuous_subtype_val) = w'.toPath :=
            he.symm.trans hw'.symm
          let H' : ((P j).map continuous_subtype_val).Homotopy w'.toPath :=
            (Path.Homotopy.refl ((P j).map continuous_subtype_val)).cast rfl htop'
          have hH' (z : I × I) : H' z ∈ K := by
            change pseg z.2 ∈ carrier (insert b S) ∩ U
            have hz := hCi ⟨z.2, rfl⟩
            exact ⟨mem_iUnion₂.mpr ⟨b, Finset.mem_insert_self _ _, hz.1⟩, hz.2⟩
          refine ⟨{
            word := w'
            top := liftTarget (P j) w'.toPath H' hH'
            homotopy := liftHomotopy (P j) w'.toPath H' hH'
            top_eq_word := ?_ }⟩
          apply Path.ext
          funext t
          rfl
      let d (j : Fin (n + 1)) : SegmentDatum (insert b S) U K (P j) :=
        Classical.choice (hdatum j)
      let Q : (j : Fin (n + 1)) → Path (v j.castSucc) (v j.succ) :=
        fun j => (d j).top
      let cat : Path (v 0) (v (Fin.last (n + 1))) := Path.concat v Q
      let Hcat : (Path.concat v P).Homotopy cat :=
        Path.Homotopy.concat v P Q (fun j => (d j).homotopy)
      let Hsub : (Path.concat v P).Homotopy (qY.subpath (s 0) (s (Fin.last (n + 1)))) :=
        Path.Homotopy.concatSubpath qY s
      have hxv : xp = v 0 := by
        change xp = qY (s 0)
        rw [hs0, qY.source]
      have hyv : yp = v (Fin.last (n + 1)) := by
        change yp = qY (s (Fin.last (n + 1)))
        rw [hs1, qY.target]
      let cat' : Path xp yp := cat.cast hxv hyv
      have hsub : (qY.subpath (s 0) (s (Fin.last (n + 1)))).cast hxv hyv = qY := by
        apply Path.ext
        funext t
        change qY.subpath (s 0) (s (Fin.last (n + 1))) t = qY t
        rw [hs0, hs1]
        exact congrArg (fun r : Path (qY 0) (qY 1) => r t) (Path.subpath_zero_one qY)
      let Htop : qY.Homotopy cat' :=
        ((Hsub.symm.trans Hcat).pathCast hxv hyv).cast hsub rfl
      let Htotal : pY.Homotopy cat' := FY.trans Htop
      obtain ⟨seedOwner, hseedOwner, hseedCell⟩ :=
        mem_iUnion₂.mp (v 0).property.1
      let seed : CellWord (insert b S) U (v 0 : stablePlane) (v 0 : stablePlane) :=
        .atom seedOwner hseedOwner (Path.refl (v 0 : stablePlane))
          (fun _ => ⟨hseedCell, (v 0).property.2⟩)
      let vw : Fin (n + 2) → stablePlane := fun j => (v j : stablePlane)
      let W : (j : Fin (n + 1)) → CellWord (insert b S) U
          (vw j.castSucc) (vw j.succ) := fun j => (d j).word
      let wcat : CellWord (insert b S) U (vw 0) (vw (Fin.last (n + 1))) :=
        concatWord vw W seed
      have hcatword : cat.map continuous_subtype_val = wcat.toPath := by
        have hQ : (fun j : Fin (n + 1) => (Q j).map continuous_subtype_val) =
            (fun j => (W j).toPath) := by
          funext j
          exact (d j).top_eq_word
        have hseed : seed.toPath = Path.refl (vw 0) := by
          simp [seed, vw, CellWord.toPath]
        have hword : (concatWord vw W seed).toPath =
            Path.concat vw (fun j => (W j).toPath) :=
          concatWord_toPath vw W seed hseed
        change (Path.concat v Q).map continuous_subtype_val =
          (concatWord vw W seed).toPath
        rw [concat_map, hword, hQ]
        simpa only [vw, Function.comp_apply, Function.comp_def]
      have hxw : x = vw 0 := congrArg Subtype.val hxv
      have hyw : y = vw (Fin.last (n + 1)) := congrArg Subtype.val hyv
      let w : CellWord (insert b S) U x y := wcat.cast hxw hyw
      have hsource : pY.map continuous_subtype_val = p := by
        apply Path.ext
        funext t
        rfl
      have htarget : cat'.map continuous_subtype_val = w.toPath := by
        change (cat.cast hxv hyv).map continuous_subtype_val =
          (wcat.cast hxw hyw).toPath
        rw [CellWord.cast_toPath]
        apply Path.ext
        funext t
        change (cat t : stablePlane) = wcat.toPath t
        exact congrArg (fun r : Path (vw 0) (vw (Fin.last (n + 1))) => r t) hcatword
      let H : p.Homotopy w.toPath :=
        (Htotal.map ⟨Subtype.val, continuous_subtype_val⟩).cast hsource htarget
      refine ⟨w, H, ?_⟩
      intro z
      exact (Htotal z).property

/-! Public outputs expose actual continuous paths and actual endpoint-fixed
square homotopies, together with a strict full SINGLE-cell partition. -/
/-- Arbitrary endpoints and every threshold. The whole finite original
stopping family is handled internally; neither attachment LPC nor a supplied
segmentation/classifier is a public hypothesis. -/
theorem all_threshold_finite_cell_open_region_path_segmentation
    (level : ℕ) (S : Finset GCell) (hS : ∀ b ∈ S, GlobalStops level b)
    (U : Set stablePlane) (hU : IsOpen U)
    (x y : ↥(⋃ b ∈ S, globalCell b)) (γ : Path x y)
    (hγ : ∀ t : I, (γ t : stablePlane) ∈ U) :
    let p : Path (x : stablePlane) (y : stablePlane) := γ.map continuous_subtype_val
    ∃ (q : Path (x : stablePlane) (y : stablePlane)) (H : p.Homotopy q)
      (n : ℕ) (s : Fin (n + 2) → I),
      StrictMono s ∧ s 0 = 0 ∧ s (Fin.last (n + 1)) = 1 ∧
      (∀ j : Fin (n + 1), ∃ b ∈ S,
        range (q.subpath (s j.castSucc) (s j.succ)) ⊆ globalCell b ∩ U) ∧
      ∀ z : I × I, H z ∈ (⋃ b ∈ S, globalCell b) ∩ U := by
  classical
  dsimp only
  let p : Path (x : stablePlane) (y : stablePlane) := γ.map continuous_subtype_val
  have hp (t : I) : p t ∈ carrier S ∩ U := ⟨(γ t).property, hγ t⟩
  obtain ⟨w, H, hH⟩ := family_word_replacement level U hU S hS p hp
  obtain ⟨n, s, hs, hs0, hs1, hsegments⟩ := word_partition w
  exact ⟨w.toPath, H, n, s, hs, hs0, hs1, hsegments, hH⟩
end RauzyN4.GlobalSingleCellSegmentation

end
end GlobalUnitSingle

section GlobalUnitOpenFG
noncomputable section
namespace RauzyN4.GlobalOpenUnion
open Set Topology
open scoped Classical unitInterval
open GlobalPairEmbedding GlobalCellControl
open OriginalStopping
open MainlineFinitePortGenerators
open GlobalSingleCellSegmentation
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem global_finite_open_union_pi1_generators
    (level : ℕ) (S : Finset GCell) (hS : ∀ b ∈ S, GlobalStops level b)
    (base : ↥(interior (⋃ b ∈ S, globalCell b))) :
    ∃ (n : ℕ) (loops : Fin n → Path base base),
      Function.Surjective
        (FreeGroup.lift
          (β := FundamentalGroup ↥(interior (⋃ b ∈ S, globalCell b)) base)
          (fun j => (Path.Homotopic.Quotient.mk (loops j) :
            FundamentalGroup ↥(interior (⋃ b ∈ S, globalCell b)) base))) := by
  classical
  let P0 : Set stablePlane := ⋃ b ∈ S, globalCell b
  let piece : ↥S → Set stablePlane := fun b => globalCell b.val ∩ interior P0
  have hCP (b : ↥S) : globalCell b.val ⊆ P0 := by
    intro x hx
    exact Set.mem_iUnion₂.mpr ⟨b.val, b.property, hx⟩
  letI : ∀ b : ↥S, SimplyConnectedSpace ↥(piece b) := fun b =>
    globalCell_open_cut_simplyConnected b.val P0 (hCP b)
  letI : ∀ b c : ↥S, Finite (ZerothHomotopy ↥(piece b ∩ piece c)) := by
    intro b c
    have hf := (global_pair_open_components_finite level b.val c.val
      (hS b.val b.property) (hS c.val c.property) P0
      (Set.union_subset (hCP b) (hCP c)))
    have he : piece b ∩ piece c =
        (globalCell b.val ∩ globalCell c.val) ∩ interior P0 := by
      ext x
      simp only [piece, Set.mem_inter_iff]
      tauto
    rw [he]
    exact hf
  have hcover : (⋃ b : ↥S, ⋃ (_hb : b ∈ (Set.univ : Set ↥S)), piece b) =
      interior P0 := by
    ext x
    constructor
    · intro hx
      obtain ⟨b, _, hb⟩ := Set.mem_iUnion₂.mp hx
      exact hb.2
    · intro hx
      obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.mp (interior_subset hx)
      exact Set.mem_iUnion₂.mpr ⟨⟨b, hb⟩, Set.mem_univ _, ⟨hxb, hx⟩⟩
  have hseg (b0 : ↥(⋃ b : ↥S, ⋃ (_hb : b ∈ (Set.univ : Set ↥S)), piece b))
      (γ : Path b0 b0) :
      ∃ q : Path b0 b0, γ.Homotopic q ∧
        ∃ n : ℕ, ∃ s : Fin (n + 2) → I,
          s 0 = 0 ∧ s (Fin.last (n + 1)) = 1 ∧
          ∀ j : Fin (n + 1), ∃ b ∈ (Set.univ : Set ↥S),
            ∀ t : I, (q.subpath (s j.castSucc) (s j.succ) t : stablePlane) ∈ piece b := by
    let Y : Set stablePlane := ⋃ b : ↥S, ⋃ (_hb : b ∈ (Set.univ : Set ↥S)), piece b
    let inc : C(↥Y, ↥P0) := {
      toFun := fun x => ⟨x.val, interior_subset (hcover.subset x.property)⟩
      continuous_toFun := continuous_subtype_val.subtype_mk _ }
    let p : Path (inc b0) (inc b0) := γ.map inc.continuous
    obtain ⟨q, H, n, s, _hs, hs0, hs1, hpieces, hH⟩ :=
      all_threshold_finite_cell_open_region_path_segmentation level S hS
        (interior P0) isOpen_interior (inc b0) (inc b0) p
        (fun t => hcover.subset (γ t).property)
    have hqY (t : I) : q t ∈ Y := by
      have h := (hH (1,t)).2
      rw [H.apply_one] at h
      exact hcover.symm.subset h
    let qY : Path b0 b0 := {
      toFun := fun t => ⟨q t, hqY t⟩
      continuous_toFun := q.continuous.subtype_mk _
      source' := Subtype.ext q.source
      target' := Subtype.ext q.target }
    let HY : γ.Homotopy qY := {
      toFun := fun z => ⟨H z, hcover.symm.subset (hH z).2⟩
      continuous_toFun := H.continuous.subtype_mk _
      map_zero_left := fun t => Subtype.ext (H.apply_zero t)
      map_one_left := fun t => Subtype.ext (H.apply_one t)
      prop' := fun u t ht => Subtype.ext (H.prop' u t ht) }
    refine ⟨qY, ⟨HY⟩, n, s, hs0, hs1, ?_⟩
    intro j
    obtain ⟨b, hb, hp⟩ := hpieces j
    refine ⟨⟨b, hb⟩, Set.mem_univ _, ?_⟩
    intro t
    exact hp ⟨t, rfl⟩
  have hmain : ∀ b0 : ↥(⋃ b : ↥S, ⋃ (_hb : b ∈ (Set.univ : Set ↥S)), piece b),
      ∃ (n : ℕ) (loops : Fin n → Path b0 b0),
        Function.Surjective
          (FreeGroup.lift
            (β := FundamentalGroup
              ↥(⋃ b : ↥S, ⋃ (_hb : b ∈ (Set.univ : Set ↥S)), piece b) b0)
            (fun j => (Path.Homotopic.Quotient.mk (loops j) :
              FundamentalGroup
                ↥(⋃ b : ↥S, ⋃ (_hb : b ∈ (Set.univ : Set ↥S)), piece b) b0))) := by
    intro b0
    exact finite_port_generators_surjective (piece := piece) Set.univ b0 (hseg b0)
  rw [hcover] at hmain
  exact hmain base

end RauzyN4.GlobalOpenUnion

end
end GlobalUnitOpenFG

section GlobalFinalRemainders

/-! Actual full-space finite patch remainders. Refine only descendants of
selected coarse cells, never add arbitrary unselected full-space cells. -/
noncomputable section
open Set Topology
open scoped Classical
namespace RauzyN4.GlobalSafeRemainder
open OriginalStopping GlobalPairEmbedding GlobalCellControl GlobalOpenUnion
open R148ActualCofinalStoppingCores
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

def carrier (A : Finset GCell) : Set stablePlane := ⋃ c ∈ A, globalCell c

theorem carrier_compact (A : Finset GCell) : IsCompact (carrier A) :=
  A.isCompact_biUnion (fun c _ => globalCell_compact c)

theorem carrier_closed (A : Finset GCell) : IsClosed (carrier A) :=
  (carrier_compact A).isClosed

theorem carrier_mono {A B : Finset GCell} (h : A ⊆ B) : carrier A ⊆ carrier B := by
  intro x hx
  obtain ⟨c,hc,hxc⟩ := Set.mem_iUnion₂.mp hx
  exact Set.mem_iUnion₂.mpr ⟨c,h hc,hxc⟩

theorem global_layer_non_invasion
    (q : ℕ) (a b : GCell) (ha : GlobalStops q a) (hb : GlobalStops q b) (hne : a ≠ b) :
    Disjoint (interior (globalCell a)) (globalCell b) := by
  apply Set.disjoint_left.mpr
  intro x hia hxb
  by_cases hab : a.1 = b.1
  · have hw : a.2 ≠ b.2 := fun h => hne (Prod.ext hab h)
    have hi : (planeLatticeShift a.1).symm x ∈ interior (planeCell a.2) := by
      rw [globalCell, ← (planeLatticeShift a.1).image_interior] at hia
      obtain ⟨z,hz,rfl⟩ := hia
      simpa only [(planeLatticeShift a.1).symm_apply_apply] using hz
    have hx : (planeLatticeShift a.1).symm x ∈ planeCell b.2 := by
      rw [hab]
      exact unshift_mem b hxb
    exact Set.disjoint_left.mp
      (R148ActualStoppingLayerHit.stopping_layer_non_invasion q a.2 b.2
        ((mem_stoppingWords q a.2).mpr ha.2) ((mem_stoppingWords q b.2).mpr hb.2) hw) hi hx
  · exact Set.disjoint_left.mp (original_translates_avoid_interior hb.1 ha.1 (Ne.symm hab))
      (globalCell_subset_parent b hb.1 hxb)
      (interior_mono (globalCell_subset_parent a ha.1) hia)

/-- Every source alias containing an interior point must be selected. -/
theorem all_global_hits_selected (q : ℕ) (A : Finset GCell)
    (hA : ∀ c ∈ A, GlobalStops q c) (x : stablePlane) (hx : x ∈ interior (carrier A)) :
    ∀ c : GCell, GlobalStops q c → x ∈ globalCell c → c ∈ A := by
  intro c hc hxc
  by_contra hn
  have hcl : x ∈ closure (interior (globalCell c)) := by
    rwa [globalCell_regular_closed c]
  obtain ⟨z,hzA,hzC⟩ := mem_closure_iff.mp hcl (interior (carrier A)) isOpen_interior hx
  obtain ⟨a,ha,hza⟩ := Set.mem_iUnion₂.mp (interior_subset hzA)
  have hca : c ≠ a := fun he => hn (he.symm ▸ ha)
  exact Set.disjoint_left.mp (global_layer_non_invasion q c a hc (hA a ha) hca) hzC hza

theorem carrier_partition (A J : Finset GCell) (hJA : J ⊆ A) :
    carrier A = carrier (A \ J) ∪ carrier J := by
  ext x
  constructor
  · intro hx
    obtain ⟨c,hc,hxc⟩ := Set.mem_iUnion₂.mp hx
    by_cases hj : c ∈ J
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨c,hj,hxc⟩)
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨c,Finset.mem_sdiff.mpr ⟨hc,hj⟩,hxc⟩)
  · rintro (hx | hx)
    · exact carrier_mono Finset.sdiff_subset hx
    · exact carrier_mono hJA hx

/-- Exact set equality for any selected deletion in a complete global layer. -/
theorem selected_global_remainder_eq (q : ℕ) (A J : Finset GCell)
    (hA : ∀ c ∈ A, GlobalStops q c) (hJA : J ⊆ A) :
    interior (carrier A) \ carrier J = interior (carrier (A \ J)) := by
  apply Subset.antisymm
  · have hsub : interior (carrier A) \ carrier J ⊆ carrier (A \ J) := by
      intro x hx
      have ha := interior_subset hx.1
      rw [carrier_partition A J hJA] at ha
      exact ha.resolve_right hx.2
    have hopen : IsOpen (interior (carrier A) \ carrier J) :=
      isOpen_interior.sdiff (carrier_closed J)
    exact (subset_interior_iff_isOpen.mpr hopen).trans (interior_mono hsub)
  · intro x hx
    refine ⟨interior_mono (carrier_mono Finset.sdiff_subset) hx,?_⟩
    intro hxJ
    obtain ⟨c,hc,hxc⟩ := Set.mem_iUnion₂.mp hxJ
    have hall := all_global_hits_selected q (A \ J)
      (fun b hb => hA b (Finset.mem_sdiff.mp hb).1) x hx c (hA c (hJA hc)) hxc
    exact (Finset.mem_sdiff.mp hall).2 hc

/-- Entire original descendants, retaining their coarse lattice source. -/
def refinedCells (A : Finset GCell) (r : ℕ) : Finset GCell :=
  A.biUnion (fun c => (refiningStoppingWords r c.2).image (fun b => (c.1,b)))

theorem refinedCells_stops (q r : ℕ) (A : Finset GCell)
    (hA : ∀ c ∈ A, GlobalStops q c) :
    ∀ c ∈ refinedCells A r, GlobalStops r c := by
  intro c hc
  obtain ⟨a,ha,hw⟩ := Finset.mem_biUnion.mp hc
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hw
  refine ⟨(hA a ha).1,?_⟩
  exact (mem_stoppingWords r b).mp (Finset.mem_filter.mp hb).1

theorem refined_cover_eq (q r : ℕ) (hqr : q ≤ r) (A : Finset GCell)
    (hA : ∀ c ∈ A, GlobalStops q c) : carrier (refinedCells A r) = carrier A := by
  ext x
  constructor
  · intro hx
    obtain ⟨c,hc,hxc⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨a,ha,hc'⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hc'
    have hsub : planeCell b ⊆ planeCell a.2 := (Finset.mem_filter.mp hb).2
    exact Set.mem_iUnion₂.mpr ⟨a,ha,Set.image_mono hsub hxc⟩
  · intro hx
    obtain ⟨a,ha,hxa⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨z,hz,rfl⟩ := hxa
    rw [whole_cell_refinement_cover hqr a.2 (hA a ha).2] at hz
    obtain ⟨b,hb,hzb⟩ := Set.mem_iUnion₂.mp hz
    exact Set.mem_iUnion₂.mpr ⟨(a.1,b),
      Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_image.mpr ⟨b,hb,rfl⟩⟩,⟨z,hzb,rfl⟩⟩

def safeCells (A : Finset GCell) (r : ℕ) : Finset GCell :=
  (refinedCells A r).filter (fun c => globalCell c ⊆ interior (carrier A))

def safeCore (A : Finset GCell) (r : ℕ) : Set stablePlane := carrier (safeCells A r)

def remainderCells (A : Finset GCell) (r : ℕ) : Finset GCell :=
  refinedCells A r \ safeCells A r

theorem safeCore_compact (A : Finset GCell) (r : ℕ) : IsCompact (safeCore A r) :=
  carrier_compact _

theorem safeCore_subset (A : Finset GCell) (r : ℕ) : safeCore A r ⊆ interior (carrier A) := by
  intro x hx
  obtain ⟨c,hc,hxc⟩ := Set.mem_iUnion₂.mp hx
  exact (Finset.mem_filter.mp hc).2 hxc

theorem actual_global_safe_remainder_eq (q r : ℕ) (hqr : q ≤ r) (A : Finset GCell)
    (hA : ∀ c ∈ A, GlobalStops q c) :
    interior (carrier A) \ safeCore A r = interior (carrier (remainderCells A r)) := by
  have h := selected_global_remainder_eq r (refinedCells A r) (safeCells A r)
    (refinedCells_stops q r A hA) (Finset.filter_subset _ _)
  rw [refined_cover_eq q r hqr A hA] at h
  exact h

/-- Every complete full-space mixed-source safe remainder, at every later
threshold and every actual basepoint, has finitely generated pi1. -/
theorem global_safe_remainder_pi1_generators
    (q r : ℕ) (hqr : q ≤ r) (A : Finset GCell)
    (hA : ∀ c ∈ A, GlobalStops q c)
    (base : ↥(interior (carrier A) \ safeCore A r)) :
    ∃ (n : ℕ) (loops : Fin n → Path base base),
      Function.Surjective
        (FreeGroup.lift
          (β := FundamentalGroup ↥(interior (carrier A) \ safeCore A r) base)
          (fun j => (Path.Homotopic.Quotient.mk (loops j) :
            FundamentalGroup ↥(interior (carrier A) \ safeCore A r) base))) := by
  have hR : ∀ c ∈ remainderCells A r, GlobalStops r c :=
    fun c hc => refinedCells_stops q r A hA c (Finset.mem_sdiff.mp hc).1
  have hall := global_finite_open_union_pi1_generators r (remainderCells A r) hR
  change ∀ z : ↥(interior (carrier (remainderCells A r))),
    ∃ (n : ℕ) (loops : Fin n → Path z z),
      Function.Surjective
        (FreeGroup.lift (β := FundamentalGroup ↥(interior (carrier (remainderCells A r))) z)
          (fun j => (Path.Homotopic.Quotient.mk (loops j) :
            FundamentalGroup ↥(interior (carrier (remainderCells A r))) z))) at hall
  rw [← actual_global_safe_remainder_eq q r hqr A hA] at hall
  exact hall base

/-- A uniform mesh bound is unaffected by the coarse lattice position. -/
theorem global_stopping_mesh (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ r : ℕ, N ≤ r → ∀ c : GCell, GlobalStops r c →
      ∀ x ∈ globalCell c, ∀ y ∈ globalCell c, dist x y < ε := by
  obtain ⟨N,hN⟩ := eventually_whole_stopping_cell_mesh ε hε
  refine ⟨N,?_⟩
  intro r hr c hc x hx y hy
  obtain ⟨x',hx',rfl⟩ := hx
  obtain ⟨y',hy',rfl⟩ := hy
  rw [shift_dist]
  exact hN r hr c.2 ((mem_stoppingWords r c.2).mpr hc.2) x' hx' y' hy'

/-- One positive ambient buffer works for EVERY sufficiently fine actual
full-space safety core, and retains every incident refined descendant. -/
theorem global_compact_buffer_cofinal
    (q : ℕ) (A : Finset GCell) (hA : ∀ c ∈ A, GlobalStops q c)
    (K : Set stablePlane) (hK : IsCompact K) (hKB : K ⊆ interior (carrier A)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ, q ≤ N ∧ ∀ r : ℕ, N ≤ r →
      Metric.thickening ρ K ⊆ interior (safeCore A r) ∧
      ∀ x ∈ Metric.thickening ρ K, ∀ c ∈ refinedCells A r,
        x ∈ globalCell c → c ∈ safeCells A r := by
  obtain ⟨δ,hδ,hbuffer⟩ := hK.exists_cthickening_subset_open isOpen_interior hKB
  let ρ : ℝ := δ/3
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρδ : ρ < δ := by dsimp [ρ]; linarith
  have htwoρ : ρ+ρ < δ := by dsimp [ρ]; linarith
  obtain ⟨N,hmesh⟩ := global_stopping_mesh ρ hρ
  refine ⟨ρ,hρ,max q N,le_max_left _ _,?_⟩
  intro r hr
  have hqr : q ≤ r := (le_max_left _ _).trans hr
  have hNr : N ≤ r := (le_max_right _ _).trans hr
  have hretain : ∀ x ∈ Metric.thickening ρ K, ∀ c ∈ refinedCells A r,
      x ∈ globalCell c → c ∈ safeCells A r := by
    intro x hx c hc hxc
    obtain ⟨k,hk,hxk⟩ := Metric.mem_thickening_iff.mp hx
    refine Finset.mem_filter.mpr ⟨hc,?_⟩
    intro z hz
    have hzx := hmesh r hNr c (refinedCells_stops q r A hA c hc) z hz x hxc
    have hzk : dist z k < δ :=
      (dist_triangle z x k).trans_lt ((add_lt_add hzx hxk).trans htwoρ)
    exact hbuffer (Metric.mem_cthickening_of_dist_le z k δ K hk hzk.le)
  have hcover : Metric.thickening ρ K ⊆ safeCore A r := by
    intro x hx
    obtain ⟨k,hk,hxk⟩ := Metric.mem_thickening_iff.mp hx
    have hxB : x ∈ interior (carrier A) :=
      hbuffer (Metric.mem_cthickening_of_dist_le x k δ K hk (hxk.trans hρδ).le)
    have hxA := interior_subset hxB
    rw [← refined_cover_eq q r hqr A hA] at hxA
    obtain ⟨c,hc,hxc⟩ := Set.mem_iUnion₂.mp hxA
    exact Set.mem_iUnion₂.mpr ⟨c,hretain x hx c hc hxc,hxc⟩
  exact ⟨(subset_interior_iff_isOpen.mpr Metric.isOpen_thickening).trans
    (interior_mono hcover),hretain⟩

/-- Every compact subset of the actual mixed-source open patch is contained
in the interior of EVERY sufficiently fine compact core. -/
theorem global_compact_eventually_in_safeCore
    (q : ℕ) (A : Finset GCell) (hA : ∀ c ∈ A, GlobalStops q c)
    (K : Set stablePlane) (hK : IsCompact K) (hKB : K ⊆ interior (carrier A)) :
    ∃ N : ℕ, q ≤ N ∧ ∀ r : ℕ, N ≤ r → K ⊆ interior (safeCore A r) := by
  obtain ⟨ρ,hρ,N,hqN,hN⟩ := global_compact_buffer_cofinal q A hA K hK hKB
  refine ⟨N,hqN,?_⟩
  intro r hr x hx
  apply (hN r hr).1
  exact Metric.mem_thickening_iff.mpr ⟨x,hx,by simpa only [dist_self] using hρ⟩

/-- A compact actual core around every prescribed compact subset, with
finitely generated groups for ALL points of its complete actual remainder. -/
theorem global_compact_core_with_fg_remainder
    (q : ℕ) (A : Finset GCell) (hA : ∀ c ∈ A, GlobalStops q c)
    (K : Set stablePlane) (hK : IsCompact K) (hKB : K ⊆ interior (carrier A)) :
    ∃ r : ℕ, q ≤ r ∧ IsCompact (safeCore A r) ∧
      K ⊆ interior (safeCore A r) ∧ safeCore A r ⊆ interior (carrier A) ∧
      ∀ base : ↥(interior (carrier A) \ safeCore A r),
        ∃ (n : ℕ) (loops : Fin n → Path base base),
          Function.Surjective
            (FreeGroup.lift
              (β := FundamentalGroup ↥(interior (carrier A) \ safeCore A r) base)
              (fun j => (Path.Homotopic.Quotient.mk (loops j) :
                FundamentalGroup ↥(interior (carrier A) \ safeCore A r) base))) := by
  obtain ⟨N,hqN,hN⟩ := global_compact_eventually_in_safeCore q A hA K hK hKB
  exact ⟨N,hqN,safeCore_compact A N,hN N le_rfl,safeCore_subset A N,
    global_safe_remainder_pi1_generators q N hqN A hA⟩

/-- Genuine refinement of every selected descendant, preserving its original
coarse source and the WHOLE inclusion, not merely one address. -/
theorem refinedCells_refining_cover (r s : ℕ) (hrs : r ≤ s) (A : Finset GCell)
    (c : GCell) (hc : c ∈ refinedCells A r) (x : stablePlane) (hxc : x ∈ globalCell c) :
    ∃ d ∈ refinedCells A s, x ∈ globalCell d ∧ globalCell d ⊆ globalCell c := by
  obtain ⟨a,ha,hc'⟩ := Finset.mem_biUnion.mp hc
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hc'
  obtain ⟨z,hz,rfl⟩ := hxc
  have hbR : StopsAt r b := (mem_stoppingWords r b).mp (Finset.mem_filter.mp hb).1
  have hbA : planeCell b ⊆ planeCell a.2 := (Finset.mem_filter.mp hb).2
  obtain ⟨d,hd,hzd,hdb⟩ := exists_refining_stopping_cell hrs b hbR hz
  have hdA : d ∈ refiningStoppingWords s a.2 :=
    Finset.mem_filter.mpr ⟨hd,hdb.trans hbA⟩
  exact ⟨(a.1,d),Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_image.mpr ⟨d,hdA,rfl⟩⟩,
    ⟨z,hzd,rfl⟩,Set.image_mono hdb⟩

/-- The actual safety kernels form an increasing compact exhaustion. -/
theorem safeCore_monotone (A : Finset GCell) : Monotone (safeCore A) := by
  intro r s hrs x hx
  obtain ⟨c,hc,hxc⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨hcRef,hcB⟩ := Finset.mem_filter.mp hc
  obtain ⟨d,hd,hxd,hdc⟩ := refinedCells_refining_cover r s hrs A c hcRef x hxc
  exact Set.mem_iUnion₂.mpr ⟨d,Finset.mem_filter.mpr ⟨hd,hdc.trans hcB⟩,hxd⟩

end RauzyN4.GlobalSafeRemainder
end
end GlobalFinalRemainders


section GlobalFinalLayer

/-! Full-space all-source stabilization and exact hit criterion.
Arbitrary lattice subsets are closed because the integer lattice is closed
and discrete, and every stopping shape is compact. No bounded sampling. -/
noncomputable section
open Set Pointwise Topology
open scoped Classical
namespace RauzyN4.GlobalLayerControl
open OriginalStopping GlobalPairEmbedding GlobalCellControl GlobalSafeRemainder
open R148ActualExteriorNeighborhoodCover
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

def shapeUnion (w : OriginalStopping.Blocks) (Q : Set Z4) : Set R4 :=
  cylinder w + latticeVec '' Q

theorem shapeUnion_closed (w : OriginalStopping.Blocks) (Q : Set Z4) :
    IsClosed (shapeUnion w Q) :=
  (latticeVec_isClosedEmbedding.isClosedMap Q (isClosed_discrete Q)).add_left_of_isCompact
    (cylinder_compact w)

theorem shapeUnion_mem (w : OriginalStopping.Blocks) (A : Set GCell) (x : stablePlane) :
    (x : R4) ∈ shapeUnion w {s : Z4 | IsA3 s ∧ (s,w) ∈ A} ↔
      ∃ s : Z4, IsA3 s ∧ (s,w) ∈ A ∧ x ∈ globalCell (s,w) := by
  constructor
  · rintro ⟨z,hz,l,⟨s,hs,rfl⟩,he⟩
    let y : stablePlane := ⟨z,originalTile_subset_plane (cylinder_subset_tile w hz)⟩
    refine ⟨s,hs.1,hs.2,y,hz,?_⟩
    apply Subtype.ext
    change proj s+z = (x : R4)
    rw [proj_on_a3 hs.1,add_comm]
    exact he
  · rintro ⟨s,hs,hA,z,hz,he⟩
    refine ⟨(z : R4),hz,latticeVec s,⟨s,⟨hs,hA⟩,rfl⟩,?_⟩
    have h := congrArg Subtype.val he
    change proj s+(z : R4) = (x : R4) at h
    simpa only [proj_on_a3 hs,add_comm] using h

def layerUnion (q : ℕ) (A : Set GCell) : Set stablePlane :=
  {x | ∃ c : GCell, GlobalStops q c ∧ c ∈ A ∧ x ∈ globalCell c}

theorem layerUnion_eq_shapes (q : ℕ) (A : Set GCell) :
    layerUnion q A = ⋃ w ∈ stoppingWords q,
      Subtype.val ⁻¹' shapeUnion w {s : Z4 | IsA3 s ∧ (s,w) ∈ A} := by
  ext x
  constructor
  · rintro ⟨c,hc,hA,hx⟩
    exact Set.mem_iUnion₂.mpr ⟨c.2,(mem_stoppingWords q c.2).mpr hc.2,
      (shapeUnion_mem c.2 A x).mpr ⟨c.1,hc.1,hA,hx⟩⟩
  · intro hx
    obtain ⟨w,hw,hx⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨s,hs,hA,hx⟩ := (shapeUnion_mem w A x).mp hx
    exact ⟨(s,w),⟨hs,(mem_stoppingWords q w).mp hw⟩,hA,hx⟩

/-- ANY subfamily of one complete global stopping layer has closed union. -/
theorem arbitrary_layerUnion_closed (q : ℕ) (A : Set GCell) : IsClosed (layerUnion q A) := by
  rw [layerUnion_eq_shapes]
  exact isClosed_biUnion_finset (fun w _ =>
    (shapeUnion_closed w _).preimage continuous_subtype_val)

/-- Every stable-plane point belongs to an actual full-space layer cell. -/
theorem global_layer_cover (q : ℕ) (x : stablePlane) :
    ∃ c : GCell, GlobalStops q c ∧ x ∈ globalCell c := by
  obtain ⟨s,hs,hxs⟩ := original_lattice_cover x.val x.property
  change x ∈ planeTranslate s at hxs
  rw [← planeLatticeShift_tile hs] at hxs
  obtain ⟨z,hz,rfl⟩ := hxs
  rw [stopping_layer_plane_cover q] at hz
  obtain ⟨w,hw,hzw⟩ := Set.mem_iUnion₂.mp hz
  exact ⟨(s,w),⟨hs,(mem_stoppingWords q w).mp hw⟩,z,hzw,rfl⟩

/-- The radius is fixed BEFORE the nearby point and ALL its source aliases. -/
theorem all_global_sources_near_point (q : ℕ) (x : stablePlane) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : stablePlane, dist y x < δ →
      ∀ c : GCell, GlobalStops q c → y ∈ globalCell c → x ∈ globalCell c := by
  let A : Set GCell := {c | x ∉ globalCell c}
  have hclosed := arbitrary_layerUnion_closed q A
  have hx : x ∉ layerUnion q A := by
    rintro ⟨c,hc,hmiss,hhit⟩
    exact hmiss hhit
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hclosed.isOpen_compl.mem_nhds hx)
  refine ⟨δ,hδ,?_⟩
  intro y hy c hc hyc
  by_contra hxc
  exact (hball hy) ⟨c,hc,hxc,hyc⟩

/-- Full-space HIT: no assumption that the point lies in one central tile interior. -/
theorem global_layer_hit_iff (q : ℕ) (A : Finset GCell)
    (hA : ∀ c ∈ A, GlobalStops q c) (x : stablePlane) :
    x ∈ interior (carrier A) ↔
      ∀ c : GCell, GlobalStops q c → x ∈ globalCell c → c ∈ A := by
  constructor
  · exact all_global_hits_selected q A hA x
  · intro hall
    obtain ⟨δ,hδ,hnear⟩ := all_global_sources_near_point q x
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.mem_of_superset (Metric.ball_mem_nhds x hδ)
    intro y hy
    obtain ⟨c,hc,hyc⟩ := global_layer_cover q y
    exact Set.mem_iUnion₂.mpr ⟨c,hall c hc (hnear y hy c hc hyc),hyc⟩

end RauzyN4.GlobalLayerControl
end
end GlobalFinalLayer


section GlobalFinalCapture

/-! Actual finite local captures on BOTH sides of every original lattice tile.
All boundary aliases are retained. The whole chosen patch is small; this is
not an assumption that an arbitrary loop is nullhomotopic in that patch. -/
noncomputable section
open Set Pointwise Topology
open scoped Classical
namespace RauzyN4.GlobalLocalCapture
open OriginalStopping GlobalPairEmbedding GlobalCellControl GlobalSafeRemainder GlobalLayerControl
open R148ActualExteriorNeighborhoodCover
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

/-- Properness of the ACTUAL global stopping family on every compact set. -/
theorem cells_meeting_compact_finite (q : ℕ) (K : Set stablePlane) (hK : IsCompact K) :
    {c : GCell | GlobalStops q c ∧ (globalCell c ∩ K).Nonempty}.Finite := by
  let D : Set R4 := (Subtype.val '' K) - originalTile
  have heq : D = (fun z : R4 × R4 => z.1-z.2) ''
      ((Subtype.val '' K) ×ˢ originalTile) := by
    ext z
    constructor
    · rintro ⟨a,ha,b,hb,rfl⟩
      exact ⟨(a,b),⟨ha,hb⟩,rfl⟩
    · rintro ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩
      exact ⟨a,ha,b,hb,rfl⟩
  have hD : IsCompact D := by
    rw [heq]
    exact ((hK.image continuous_subtype_val).prod originalTile_isCompact).image
      (continuous_fst.sub continuous_snd)
  have hpos : (latticeVec ⁻¹' D).Finite :=
    (latticeVec_isClosedEmbedding.isCompact_preimage hD).finite_of_discrete
  apply (hpos.prod (stoppingWords q).finite_toSet).subset
  rintro c ⟨hc,x,hxc,hxK⟩
  refine ⟨?_,(mem_stoppingWords q c.2).mpr hc.2⟩
  obtain ⟨z,hz,he⟩ := hxc
  change latticeVec c.1 ∈ (Subtype.val '' K) - originalTile
  refine ⟨(x : R4),⟨x,hxK,rfl⟩,(z : R4),cylinder_subset_tile c.2 hz,?_⟩
  have he' := congrArg Subtype.val he
  change proj c.1+(z : R4) = (x : R4) at he'
  rw [proj_on_a3 hc.1] at he'
  change (x : R4) - (z : R4) = latticeVec c.1
  rw [← he',add_sub_cancel_right]

theorem hit_sources_finite (q : ℕ) (p : stablePlane) :
    {c : GCell | GlobalStops q c ∧ p ∈ globalCell c}.Finite := by
  apply (cells_meeting_compact_finite q {p} isCompact_singleton).subset
  intro c hc
  exact ⟨hc.1,p,hc.2,rfl⟩

def hitStar (q : ℕ) (p : stablePlane) : Finset GCell := (hit_sources_finite q p).toFinset

@[simp] theorem mem_hitStar (q : ℕ) (p : stablePlane) (c : GCell) :
    c ∈ hitStar q p ↔ GlobalStops q c ∧ p ∈ globalCell c := by
  simp [hitStar]

def side (central : Z4) (inside : Bool) : Set stablePlane :=
  if inside then interior (planeTranslate central) else (planeTranslate central)ᶜ

def allowed (central : Z4) (inside : Bool) (s : Z4) : Prop :=
  if inside then s = central else s ≠ central

def localPatch (q : ℕ) (central : Z4) (inside : Bool) (p : stablePlane) : Finset GCell :=
  (hitStar q p).filter (fun c => allowed central inside c.1)

theorem localPatch_stops (q : ℕ) (central : Z4) (inside : Bool) (p : stablePlane) :
    ∀ c ∈ localPatch q central inside p, GlobalStops q c := by
  intro c hc
  exact ((mem_hitStar q p c).mp (Finset.mem_filter.mp hc).1).1

theorem side_source_allowed (q : ℕ) (central : Z4) (hc : IsA3 central)
    (inside : Bool) (y : stablePlane) (hy : y ∈ side central inside)
    (c : GCell) (hcs : GlobalStops q c) (hyc : y ∈ globalCell c) :
    allowed central inside c.1 := by
  cases inside with
  | false =>
    change c.1 ≠ central
    intro he
    have h := globalCell_subset_parent c hcs.1 hyc
    rw [he] at h
    exact hy h
  | true =>
    change c.1 = central
    by_contra he
    exact Set.disjoint_left.mp (original_translates_avoid_interior hcs.1 hc he)
      (globalCell_subset_parent c hcs.1 hyc) hy

theorem global_cell_at_parent (q : ℕ) (central : Z4) (hc : IsA3 central)
    (y : stablePlane) (hy : y ∈ planeTranslate central) :
    ∃ b : OriginalStopping.Blocks, StopsAt q b ∧ y ∈ globalCell (central,b) := by
  rw [← planeLatticeShift_tile hc] at hy
  obtain ⟨z,hz,rfl⟩ := hy
  rw [stopping_layer_plane_cover q] at hz
  obtain ⟨b,hb,hzb⟩ := Set.mem_iUnion₂.mp hz
  exact ⟨b,(mem_stoppingWords q b).mp hb,z,hzb,rfl⟩

/-- The open exterior patch cannot silently retain ANY central boundary point. -/
theorem localPatch_interior_subset_side (q : ℕ) (central : Z4) (hc : IsA3 central)
    (inside : Bool) (p : stablePlane) :
    interior (carrier (localPatch q central inside p)) ⊆ side central inside := by
  cases inside with
  | true =>
    apply interior_mono
    intro x hx
    obtain ⟨c,hc',hxc⟩ := Set.mem_iUnion₂.mp hx
    have he : c.1 = central := (Finset.mem_filter.mp hc').2
    have hparent := globalCell_subset_parent c
      (localPatch_stops q central true p c hc').1 hxc
    rwa [he] at hparent
  | false =>
    intro x hx hxc
    obtain ⟨b,hb,hxb⟩ := global_cell_at_parent q central hc x hxc
    have hsel := all_global_hits_selected q (localPatch q central false p)
      (localPatch_stops q central false p) x hx (central,b) ⟨hc,hb⟩ hxb
    have hne : central ≠ central := (Finset.mem_filter.mp hsel).2
    exact hne rfl

/-- All points, both sides, arbitrary requested radius. The source radius is
chosen before ALL nearby side points, and no small-loop filling is a premise. -/
theorem both_sides_finite_patch_capture (central : Z4) (hc : IsA3 central)
    (inside : Bool) (p : stablePlane) (ε : ℝ) (hε : 0 < ε) :
    ∃ (q : ℕ) (A : Finset GCell) (δ : ℝ), 0 < δ ∧
      (∀ c ∈ A, GlobalStops q c) ∧
      side central inside ∩ Metric.ball p δ ⊆ interior (carrier A) ∧
      interior (carrier A) ⊆ side central inside ∩ Metric.ball p ε ∧
      carrier A ⊆ Metric.ball p ε := by
  obtain ⟨q,hmesh⟩ := global_stopping_mesh ε hε
  let A := localPatch q central inside p
  have hA : ∀ c ∈ A, GlobalStops q c := localPatch_stops q central inside p
  have hsmall : carrier A ⊆ Metric.ball p ε := by
    intro x hx
    obtain ⟨c,hc',hxc⟩ := Set.mem_iUnion₂.mp hx
    have hpc := ((mem_hitStar q p c).mp (Finset.mem_filter.mp hc').1).2
    exact hmesh q le_rfl c (hA c hc') x hxc p hpc
  obtain ⟨δ,hδ,hnear⟩ := all_global_sources_near_point q p
  refine ⟨q,A,δ,hδ,hA,?_,?_,hsmall⟩
  · intro y hy
    apply (global_layer_hit_iff q A hA y).mpr
    intro c hcs hyc
    exact Finset.mem_filter.mpr ⟨(mem_hitStar q p c).mpr
      ⟨hcs,hnear y hy.2 c hcs hyc⟩,
      side_source_allowed q central hc inside y hy.1 c hcs hyc⟩
  · intro x hx
    exact ⟨localPatch_interior_subset_side q central hc inside p hx,hsmall (interior_subset hx)⟩

/-- A uniform finite-patch capture together with the actual compact-core
remainder input needed by the compactification route. It is not Tucker itself. -/
theorem both_sides_compact_fg_captures (central : Z4) (hc : IsA3 central)
    (inside : Bool) (p : stablePlane) (ε : ℝ) (hε : 0 < ε) :
    ∃ (q : ℕ) (A : Finset GCell) (δ : ℝ), 0 < δ ∧
      (∀ c ∈ A, GlobalStops q c) ∧
      side central inside ∩ Metric.ball p δ ⊆ interior (carrier A) ∧
      interior (carrier A) ⊆ side central inside ∩ Metric.ball p ε ∧
      ∀ K : Set stablePlane, IsCompact K → K ⊆ interior (carrier A) →
        ∃ r : ℕ, q ≤ r ∧ IsCompact (safeCore A r) ∧
          K ⊆ interior (safeCore A r) ∧ safeCore A r ⊆ interior (carrier A) ∧
          ∀ base : ↥(interior (carrier A) \ safeCore A r),
            ∃ (n : ℕ) (loops : Fin n → Path base base),
              Function.Surjective
                (FreeGroup.lift
                  (β := FundamentalGroup ↥(interior (carrier A) \ safeCore A r) base)
                  (fun j => (Path.Homotopic.Quotient.mk (loops j) :
                    FundamentalGroup ↥(interior (carrier A) \ safeCore A r) base))) := by
  obtain ⟨q,A,δ,hδ,hA,hcapture,hsub,_⟩ := both_sides_finite_patch_capture central hc inside p ε hε
  exact ⟨q,A,δ,hδ,hA,hcapture,hsub,fun K hK hKB =>
    global_compact_core_with_fg_remainder q A hA K hK hKB⟩

end RauzyN4.GlobalLocalCapture
end
end GlobalFinalCapture

section GlobalFinalComponents

noncomputable section
open Set Topology
open scoped Classical
namespace RauzyN4.GlobalFiniteComponents
open GlobalPairEmbedding GlobalCellControl GlobalSafeRemainder GlobalLayerControl GlobalLocalCapture
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

private theorem finite_union_components
    {X : Type*} [TopologicalSpace X] {ι : Type*} [Finite ι]
    (C : ι → Set X) (U : Set X)
    (hfinite : ∀ i, Finite (ZerothHomotopy ↥(C i)))
    (hcover : U = ⋃ i, C i) : Finite (ZerothHomotopy ↥U) := by
  classical
  have hsub (i : ι) : C i ⊆ U :=
    fun _ hx => hcover.symm.subset (mem_iUnion.mpr ⟨i, hx⟩)
  let inc (i : ι) : ↥(C i) → ↥U := fun x => ⟨x.val, hsub i x.property⟩
  have hinc (i : ι) : Continuous (inc i) := continuous_subtype_val.subtype_mk _
  let f (i : ι) : ZerothHomotopy ↥(C i) → ZerothHomotopy ↥U :=
    ZerothHomotopy.lift (fun x => ZerothHomotopy.mk (inc i x))
      (fun {x y} p => Quotient.sound ⟨p.map (hinc i)⟩)
  let g : (Σ i, ZerothHomotopy ↥(C i)) → ZerothHomotopy ↥U :=
    fun z => f z.1 z.2
  have hg : Function.Surjective g := by
    intro c
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective c
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.subset x.property)
    exact ⟨⟨i, ZerothHomotopy.mk ⟨x.val, hi⟩⟩, rfl⟩
  letI : ∀ i, Finite (ZerothHomotopy ↥(C i)) := hfinite
  exact Finite.of_surjective g hg


theorem globalCell_pathConnected (c : GCell) : IsPathConnected (globalCell c) := by
  letI := R148ActualClosedSidesSimplyConnected.originalStoppingCell_simplyConnectedSpace c.2
  have hc : IsSimplyConnected (OriginalStopping.planeCell c.2) := by
    change SimplyConnectedSpace ↥(OriginalStopping.planeCell c.2)
    infer_instance
  exact (hc.isPathConnected).image (planeLatticeShift c.1).continuous

theorem global_open_patch_components_finite (A : Finset GCell) :
    Finite (ZerothHomotopy ↥(interior (carrier A))) := by
  let B : Set stablePlane := interior (carrier A)
  let pieces : ↥A → Set stablePlane := fun c => globalCell c.val ∩ B
  have hf (c : ↥A) : Finite (ZerothHomotopy ↥(pieces c)) := by
    have hC : globalCell c.val ⊆ carrier A := fun x hx =>
      Set.mem_iUnion₂.mpr ⟨c.val,c.property,hx⟩
    letI := globalCell_open_cut_simplyConnected c.val (carrier A) hC
    infer_instance
  have hcover : B = ⋃ c : ↥A, pieces c := by
    ext x
    constructor
    · intro hx
      obtain ⟨c,hc,hxc⟩ := Set.mem_iUnion₂.mp (interior_subset hx)
      exact Set.mem_iUnion.mpr ⟨⟨c,hc⟩,⟨hxc,hx⟩⟩
    · intro hx
      obtain ⟨c,hc⟩ := Set.mem_iUnion.mp hx
      exact hc.2
  exact finite_union_components pieces B hf hcover

def outerPiece (R : ℝ) (j : Fin 3 × Bool) : Set stablePlane :=
  stableChart.symm '' {y : R3Coordinates | if j.2 then R ≤ y j.1 else y j.1 ≤ -R}

@[simp] theorem mem_outerPiece (R : ℝ) (j : Fin 3 × Bool) (x : stablePlane) :
    x ∈ outerPiece R j ↔ (if j.2 then R ≤ stableChart x j.1 else stableChart x j.1 ≤ -R) := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    change (if j.2 then R ≤ y j.1 else y j.1 ≤ -R) at hy
    simpa only [stableChart.apply_symm_apply] using hy
  · intro hx
    exact ⟨stableChart x,hx,stableChart.symm_apply_apply x⟩

theorem outerPiece_pathConnected (R : ℝ) (j : Fin 3 × Bool) :
    IsPathConnected (outerPiece R j) := by
  apply IsPathConnected.image _ stableChart.symm.continuous
  rcases j with ⟨i,b⟩
  cases b with
  | true =>
    have hc : Convex ℝ {y : R3Coordinates | R ≤ y i} := by
      intro x hx y hy a b ha hb hab
      change R ≤ x i at hx
      change R ≤ y i at hy
      change R ≤ a*x i+b*y i
      calc
        R = a*R+b*R := by rw [← add_mul,hab,one_mul]
        _ ≤ a*x i+b*y i := add_le_add (mul_le_mul_of_nonneg_left hx ha)
          (mul_le_mul_of_nonneg_left hy hb)
    exact hc.isPathConnected ⟨fun _ => R,by change R ≤ R; exact le_rfl⟩
  | false =>
    have hc : Convex ℝ {y : R3Coordinates | y i ≤ -R} := by
      intro x hx y hy a b ha hb hab
      change x i ≤ -R at hx
      change y i ≤ -R at hy
      change a*x i+b*y i ≤ -R
      calc
        a*x i+b*y i ≤ a*(-R)+b*(-R) := add_le_add (mul_le_mul_of_nonneg_left hx ha)
          (mul_le_mul_of_nonneg_left hy hb)
        _ = -R := by rw [← add_mul,hab,one_mul]
    exact hc.isPathConnected ⟨fun _ => -R,by change -R ≤ -R; exact le_rfl⟩

/-- Six coordinate halfspaces give a finite connected cover at infinity.
No Schoenflies, ball recognition, or smoothness assumption is needed. -/
theorem outside_box_covered (R : ℝ) (hR : 0 ≤ R) (x : stablePlane)
    (hx : x ∉ stableChart ⁻¹' Metric.closedBall (0 : R3Coordinates) R) :
    ∃ j : Fin 3 × Bool, x ∈ outerPiece R j := by
  have hnorm : R < ‖stableChart x‖ := by
    apply lt_of_not_ge
    intro h
    apply hx
    change dist (stableChart x) 0 ≤ R
    simpa only [dist_zero_right] using h
  have hcoord : ∃ i : Fin 3, R < |stableChart x i| := by
    by_contra hn
    push_neg at hn
    have hle : ‖stableChart x‖ ≤ R :=
      (pi_norm_le_iff_of_nonneg hR).mpr (fun i => by simpa only [Real.norm_eq_abs] using hn i)
    exact (not_lt_of_ge hle) hnorm
  obtain ⟨i,hi⟩ := hcoord
  by_cases hp : R ≤ stableChart x i
  · exact ⟨(i,true),(mem_outerPiece R (i,true) x).mpr hp⟩
  · have hn : stableChart x i ≤ -R := by
      by_contra hn
      have hle : |stableChart x i| ≤ R := abs_le.mpr
        ⟨(lt_of_not_ge hn).le,(lt_of_not_ge hp).le⟩
      exact (not_lt_of_ge hle) hi
    exact ⟨(i,false),(mem_outerPiece R (i,false) x).mpr hn⟩

/-- The complement of the actual open patch has finitely many path components.
The proof covers it by six outer halfspaces plus finitely many whole omitted cells. -/
theorem global_open_patch_complement_components_finite (q : ℕ) (A : Finset GCell)
    (hA : ∀ c ∈ A, GlobalStops q c) :
    Finite (ZerothHomotopy ↥((interior (carrier A))ᶜ)) := by
  classical
  obtain ⟨r,hr⟩ := ((carrier_compact A).image stableChart.continuous).isBounded.subset_closedBall 0
  let R : ℝ := max r 0 + 1
  have hR : 0 < R := by dsimp [R]; have h := le_max_right r 0; linarith
  have hbound (x : stablePlane) (hx : x ∈ carrier A) : ‖stableChart x‖ < R := by
    have h := hr (Set.mem_image_of_mem stableChart hx)
    change dist (stableChart x) 0 ≤ r at h
    rw [dist_zero_right] at h
    have hh := le_max_left r 0
    dsimp [R]
    linarith
  let K : Set stablePlane := stableChart ⁻¹' Metric.closedBall (0 : R3Coordinates) R
  have hK : IsCompact K := stableChart.isClosedEmbedding.isCompact_preimage (isCompact_closedBall 0 R)
  let M : Finset GCell := (cells_meeting_compact_finite q K hK).toFinset.filter (fun c => c ∉ A)
  let W : Set stablePlane := (interior (carrier A))ᶜ
  let pieces : (Fin 3 × Bool) ⊕ ↥M → Set stablePlane :=
    Sum.elim (outerPiece R) (fun c => globalCell c.val)
  have houter (j : Fin 3 × Bool) : outerPiece R j ⊆ W := by
    intro x hx hxB
    have hnorm := hbound x (interior_subset hxB)
    have heval : |stableChart x j.1| ≤ ‖stableChart x‖ :=
      norm_le_pi_norm (stableChart x) j.1
    have hj := (mem_outerPiece R j x).mp hx
    cases h : j.2
    · simp only [h,Bool.false_eq_true,if_false] at hj
      have ha := neg_le_abs (stableChart x j.1)
      linarith
    · simp only [h,if_true] at hj
      have ha := le_abs_self (stableChart x j.1)
      linarith
  have homit (c : ↥M) : globalCell c.val ⊆ W := by
    intro x hx hxB
    have hc := Finset.mem_filter.mp c.property
    have hvalid := (cells_meeting_compact_finite q K hK).mem_toFinset.mp hc.1
    exact hc.2 (all_global_hits_selected q A hA x hxB c.val hvalid.1 hx)
  have hf (i : (Fin 3 × Bool) ⊕ ↥M) : Finite (ZerothHomotopy ↥(pieces i)) := by
    cases i with
    | inl j =>
      letI : PathConnectedSpace ↥(pieces (.inl j)) :=
        isPathConnected_iff_pathConnectedSpace.mp (outerPiece_pathConnected R j)
      infer_instance
    | inr c =>
      letI : PathConnectedSpace ↥(pieces (.inr c)) :=
        isPathConnected_iff_pathConnectedSpace.mp (globalCell_pathConnected c.val)
      infer_instance
  have hcover : W = ⋃ i, pieces i := by
    ext x
    constructor
    · intro hx
      by_cases hxK : x ∈ K
      · have hmiss : ∃ c : GCell, GlobalStops q c ∧ x ∈ globalCell c ∧ c ∉ A := by
          by_contra hn
          apply hx
          apply (global_layer_hit_iff q A hA x).mpr
          intro c hc hxc
          by_contra hnot
          exact hn ⟨c,hc,hxc,hnot⟩
        obtain ⟨c,hc,hxc,hnc⟩ := hmiss
        have hcM : c ∈ M := Finset.mem_filter.mpr
          ⟨(cells_meeting_compact_finite q K hK).mem_toFinset.mpr ⟨hc,x,hxc,hxK⟩,hnc⟩
        exact Set.mem_iUnion.mpr ⟨Sum.inr ⟨c,hcM⟩,hxc⟩
      · obtain ⟨j,hj⟩ := outside_box_covered R hR.le x hxK
        exact Set.mem_iUnion.mpr ⟨Sum.inl j,hj⟩
    · intro hx
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
      cases i with
      | inl j => exact houter j hi
      | inr c => exact homit c hi
  exact finite_union_components pieces W hf hcover

open R148ActualFinitePairPathComponents

/-- Finite component control survives selecting one actual path component.
This is purely topological and does not require a collar or compactification. -/
theorem finite_complement_of_pathComponent
    {X : Type*} [TopologicalSpace X] (B : Set X) (x : X) (hx : x ∈ B)
    [Finite (ZerothHomotopy ↥B)] [Finite (ZerothHomotopy ↥(Bᶜ))] :
    Finite (ZerothHomotopy ↥((pathComponentIn B x)ᶜ)) := by
  classical
  let k0 : ZerothHomotopy ↥B := ZerothHomotopy.mk ⟨x,hx⟩
  let J := {k : ZerothHomotopy ↥B // k ≠ k0}
  let pieces : Option J → Set X
    | none => Bᶜ
    | some k => pathComponentIn B (componentRepresentative k.val).val
  have hf (i : Option J) : Finite (ZerothHomotopy ↥(pieces i)) := by
    cases i with
    | none => exact inferInstanceAs (Finite (ZerothHomotopy ↥(Bᶜ)))
    | some k =>
      letI : PathConnectedSpace ↥(pieces (some k)) :=
        isPathConnected_iff_pathConnectedSpace.mp
          (isPathConnected_pathComponentIn (componentRepresentative k.val).property)
      infer_instance
  have hcover : (pathComponentIn B x)ᶜ = ⋃ i, pieces i := by
    ext y
    constructor
    · intro hy
      by_cases hyB : y ∈ B
      · let k : ZerothHomotopy ↥B := ZerothHomotopy.mk ⟨y,hyB⟩
        have hne : k ≠ k0 := by
          intro he
          apply hy
          exact joinedIn_of_zerothHomotopy_mk_eq hx hyB he.symm
        have hym : y ∈ pathComponentIn B (componentRepresentative k).val :=
          (joinedIn_to_componentRepresentative k y hyB rfl).symm
        exact Set.mem_iUnion.mpr ⟨some ⟨k,hne⟩,hym⟩
      · exact Set.mem_iUnion.mpr ⟨none,hyB⟩
    · intro hy
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hy
      cases i with
      | none =>
        intro hyΩ
        exact hi (pathComponentIn_subset hyΩ)
      | some k =>
        intro hyΩ
        have hj : JoinedIn B (componentRepresentative k.val).val x := hi.trans hyΩ.symm
        have he : ZerothHomotopy.mk (componentRepresentative k.val) =
            ZerothHomotopy.mk (⟨x,hx⟩ : ↥B) :=
          (zerothHomotopy_mk_eq_iff_joined _ _).mpr
            ((joinedIn_iff_joined (componentRepresentative k.val).property hx).mp hj)
        rw [componentRepresentative_spec] at he
        exact k.property he
  exact finite_union_components pieces _ hf hcover

/-- EVERY actual open component of the selected full-space patch has a
complement with finitely many path components, not just the whole patch. -/
theorem global_open_component_complement_finite (q : ℕ) (A : Finset GCell)
    (hA : ∀ c ∈ A, GlobalStops q c) (x : stablePlane) (hx : x ∈ interior (carrier A)) :
    Finite (ZerothHomotopy ↥((pathComponentIn (interior (carrier A)) x)ᶜ)) := by
  letI := global_open_patch_components_finite A
  letI := global_open_patch_complement_components_finite q A hA
  exact finite_complement_of_pathComponent (interior (carrier A)) x hx

theorem global_open_component_isOpen (A : Finset GCell) (x : stablePlane) :
    IsOpen (pathComponentIn (interior (carrier A)) x) := by
  letI : LocallyPathConnectedSpace stablePlane :=
    stableChart.symm.isQuotientMap.locallyPathConnectedSpace
  exact isOpen_interior.pathComponentIn x

theorem global_open_component_complement_connectedComponents_finite
    (q : ℕ) (A : Finset GCell) (hA : ∀ c ∈ A, GlobalStops q c)
    (x : stablePlane) (hx : x ∈ interior (carrier A)) :
    Finite (ConnectedComponents ↥((pathComponentIn (interior (carrier A)) x)ᶜ)) := by
  letI := global_open_component_complement_finite q A hA x hx
  exact Finite.of_surjective ZerothHomotopy.toConnectedComponents
    ZerothHomotopy.toConnectedComponents_surjective

end RauzyN4.GlobalFiniteComponents
end
end GlobalFinalComponents

section GlobalFinalArbitraryDepth

/-! Remove the common-threshold hypothesis from finite-patch statements.
Every input is still a complete actual descendant with its literal lattice source. -/
noncomputable section
open Set Topology
open scoped Classical
namespace RauzyN4.GlobalArbitraryDepth
open OriginalStopping GlobalPairEmbedding GlobalSafeRemainder GlobalOpenUnion GlobalFiniteComponents
open R148ActualCofinalStoppingCores
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

def commonDepth (A : Finset GCell) : ℕ := A.sup (fun c => (word c.2).length)

theorem word_length_le_commonDepth (A : Finset GCell) (c : GCell) (hc : c ∈ A) :
    (word c.2).length ≤ commonDepth A := by
  unfold commonDepth
  exact Finset.le_sup (f := fun d : GCell => (word d.2).length) hc

theorem refined_stops_of_sources (A : Finset GCell) (hA : ∀ c ∈ A, IsA3 c.1) (r : ℕ) :
    ∀ c ∈ refinedCells A r, GlobalStops r c := by
  intro c hc
  obtain ⟨a,ha,hc'⟩ := Finset.mem_biUnion.mp hc
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hc'
  exact ⟨hA a ha,(mem_stoppingWords r b).mp (Finset.mem_filter.mp hb).1⟩

theorem arbitrary_whole_refinement_eq (A : Finset GCell) (r : ℕ)
    (hr : ∀ c ∈ A, (word c.2).length ≤ r) : carrier (refinedCells A r) = carrier A := by
  ext x
  constructor
  · intro hx
    obtain ⟨c,hc,hxc⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨a,ha,hc'⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hc'
    exact Set.mem_iUnion₂.mpr ⟨a,ha,Set.image_mono (Finset.mem_filter.mp hb).2 hxc⟩
  · intro hx
    obtain ⟨a,ha,hxa⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨z,hz,rfl⟩ := hxa
    rw [whole_cell_refinement_cover (hr a ha) a.2 (stopsAt_own_length a.2)] at hz
    obtain ⟨b,hb,hzb⟩ := Set.mem_iUnion₂.mp hz
    exact Set.mem_iUnion₂.mpr ⟨(a.1,b),
      Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_image.mpr ⟨b,hb,rfl⟩⟩,⟨z,hzb,rfl⟩⟩

/-- Arbitrary finite mixtures of both lattice parents AND descendant depths. -/
theorem arbitrary_finite_open_union_pi1_generators (A : Finset GCell)
    (hA : ∀ c ∈ A, IsA3 c.1) (base : ↥(interior (carrier A))) :
    ∃ (n : ℕ) (loops : Fin n → Path base base),
      Function.Surjective
        (FreeGroup.lift (β := FundamentalGroup ↥(interior (carrier A)) base)
          (fun j => (Path.Homotopic.Quotient.mk (loops j) :
            FundamentalGroup ↥(interior (carrier A)) base))) := by
  have hwhole := arbitrary_whole_refinement_eq A (commonDepth A) (word_length_le_commonDepth A)
  have hall := global_finite_open_union_pi1_generators (commonDepth A)
    (refinedCells A (commonDepth A)) (refined_stops_of_sources A hA (commonDepth A))
  change ∀ z : ↥(interior (carrier (refinedCells A (commonDepth A)))),
    ∃ (n : ℕ) (loops : Fin n → Path z z),
      Function.Surjective
        (FreeGroup.lift
          (β := FundamentalGroup ↥(interior (carrier (refinedCells A (commonDepth A)))) z)
          (fun j => (Path.Homotopic.Quotient.mk (loops j) :
            FundamentalGroup ↥(interior (carrier (refinedCells A (commonDepth A)))) z))) at hall
  rw [hwhole] at hall
  exact hall base

theorem arbitrary_open_patch_complement_finite (A : Finset GCell)
    (hA : ∀ c ∈ A, IsA3 c.1) : Finite (ZerothHomotopy ↥((interior (carrier A))ᶜ)) := by
  have hwhole := arbitrary_whole_refinement_eq A (commonDepth A) (word_length_le_commonDepth A)
  have hf := global_open_patch_complement_components_finite (commonDepth A)
    (refinedCells A (commonDepth A)) (refined_stops_of_sources A hA (commonDepth A))
  rw [hwhole] at hf
  exact hf

theorem arbitrary_open_component_complement_finite (A : Finset GCell)
    (hA : ∀ c ∈ A, IsA3 c.1) (x : stablePlane) (hx : x ∈ interior (carrier A)) :
    Finite (ZerothHomotopy ↥((pathComponentIn (interior (carrier A)) x)ᶜ)) := by
  letI := global_open_patch_components_finite A
  letI := arbitrary_open_patch_complement_finite A hA
  exact finite_complement_of_pathComponent (interior (carrier A)) x hx

end RauzyN4.GlobalArbitraryDepth
end
end GlobalFinalArbitraryDepth

section GlobalFinalSaturation

/-! Every actual open component remains in the SAME finite whole-patch class.
This eliminates component-restriction group transport from the compact-core input. -/
noncomputable section
open Set Topology
open scoped Classical
namespace RauzyN4.GlobalComponentSaturation
open GlobalPairEmbedding GlobalCellControl GlobalSafeRemainder GlobalFiniteComponents
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

def componentCells (A : Finset GCell) (x : stablePlane) : Finset GCell :=
  A.filter (fun c => (globalCell c ∩ pathComponentIn (interior (carrier A)) x).Nonempty)

theorem componentCells_stops (q : ℕ) (A : Finset GCell)
    (hA : ∀ c ∈ A, GlobalStops q c) (x : stablePlane) :
    ∀ c ∈ componentCells A x, GlobalStops q c := by
  intro c hc
  exact hA c (Finset.mem_filter.mp hc).1

/-- Exact equality of original subsets: not a nerve model or chosen surrogate. -/
theorem component_eq_whole_patch (A : Finset GCell) (x : stablePlane) :
    pathComponentIn (interior (carrier A)) x = interior (carrier (componentCells A x)) := by
  let B : Set stablePlane := interior (carrier A)
  let Ω : Set stablePlane := pathComponentIn B x
  apply Subset.antisymm
  · have hsub : Ω ⊆ carrier (componentCells A x) := by
      intro y hy
      have hyB : y ∈ B := pathComponentIn_subset hy
      obtain ⟨c,hc,hyc⟩ := Set.mem_iUnion₂.mp (interior_subset hyB)
      exact Set.mem_iUnion₂.mpr ⟨c,Finset.mem_filter.mpr ⟨hc,y,hyc,hy⟩,hyc⟩
    exact (subset_interior_iff_isOpen.mpr (global_open_component_isOpen A x)).trans
      (interior_mono hsub)
  · intro y hy
    have hyB : y ∈ B := interior_mono (carrier_mono (Finset.filter_subset _ _)) hy
    obtain ⟨c,hc,hyc⟩ := Set.mem_iUnion₂.mp (interior_subset hy)
    obtain ⟨hcA,z,hzc,hzΩ⟩ := Finset.mem_filter.mp hc
    have hC : globalCell c ⊆ carrier A := fun w hw => Set.mem_iUnion₂.mpr ⟨c,hcA,hw⟩
    have hcut : IsSimplyConnected (globalCell c ∩ B) :=
      globalCell_open_cut_simplyConnected c (carrier A) hC
    have hzy : JoinedIn (globalCell c ∩ B) z y :=
      hcut.isPathConnected.joinedIn z ⟨hzc,pathComponentIn_subset hzΩ⟩ y ⟨hyc,hyB⟩
    exact hzΩ.trans (hzy.mono Set.inter_subset_right)

/-- The compactification input is paid for each individual actual open component.
The selected component's OWN whole-descendant cores are compact and cofinal;
their complements have finitely generated pi1 at EVERY actual basepoint. -/
theorem actual_component_compact_core_with_fg_remainder
    (q : ℕ) (A : Finset GCell) (hA : ∀ c ∈ A, GlobalStops q c)
    (x : stablePlane) (K : Set stablePlane) (hK : IsCompact K)
    (hKΩ : K ⊆ pathComponentIn (interior (carrier A)) x) :
    ∃ r : ℕ, q ≤ r ∧ IsCompact (safeCore (componentCells A x) r) ∧
      K ⊆ interior (safeCore (componentCells A x) r) ∧
      safeCore (componentCells A x) r ⊆ pathComponentIn (interior (carrier A)) x ∧
      ∀ base : ↥(pathComponentIn (interior (carrier A)) x \ safeCore (componentCells A x) r),
        ∃ (n : ℕ) (loops : Fin n → Path base base),
          Function.Surjective
            (FreeGroup.lift
              (β := FundamentalGroup
                ↥(pathComponentIn (interior (carrier A)) x \ safeCore (componentCells A x) r) base)
              (fun j => (Path.Homotopic.Quotient.mk (loops j) :
                FundamentalGroup
                  ↥(pathComponentIn (interior (carrier A)) x \ safeCore (componentCells A x) r) base))) := by
  have he := component_eq_whole_patch A x
  have h := global_compact_core_with_fg_remainder q (componentCells A x)
    (componentCells_stops q A hA x) K hK (hKΩ.trans he.subset)
  rw [← he] at h
  exact h

end RauzyN4.GlobalComponentSaturation
end
end GlobalFinalSaturation

section ExactGlobalConsumers
open RauzyN4 GlobalPairEmbedding GlobalSafeRemainder
example (q : ℕ) (a b : GCell) (ha : GlobalStops q a) (hb : GlobalStops q b)
    (P0 : Set stablePlane) (hP0 : globalCell a ∪ globalCell b ⊆ P0) :
    Finite (ZerothHomotopy ↥((globalCell a ∩ globalCell b) ∩ interior P0)) :=
  global_pair_open_components_finite q a b ha hb P0 hP0
example (q : ℕ) (A : Finset GCell) (hA : ∀ c ∈ A, GlobalStops q c)
    (base : ↥(interior (⋃ c ∈ A, globalCell c))) :
    ∃ (n : ℕ) (loops : Fin n → Path base base),
      Function.Surjective
        (FreeGroup.lift (β := FundamentalGroup ↥(interior (⋃ c ∈ A, globalCell c)) base)
          (fun j => (Path.Homotopic.Quotient.mk (loops j) :
            FundamentalGroup ↥(interior (⋃ c ∈ A, globalCell c)) base))) :=
  GlobalOpenUnion.global_finite_open_union_pi1_generators q A hA base
example (q r : ℕ) (hqr : q ≤ r) (A : Finset GCell)
    (hA : ∀ c ∈ A, GlobalStops q c) :
    interior (carrier A) \ safeCore A r = interior (carrier (remainderCells A r)) :=
  actual_global_safe_remainder_eq q r hqr A hA
example (q : ℕ) (A : Finset GCell) (hA : ∀ c ∈ A, GlobalStops q c) (x : stablePlane) :
    x ∈ interior (carrier A) ↔
      ∀ c : GCell, GlobalStops q c → x ∈ globalCell c → c ∈ A :=
  GlobalLayerControl.global_layer_hit_iff q A hA x

example (central : Z4) (hc : IsA3 central) (inside : Bool)
    (p : stablePlane) (ε : ℝ) (hε : 0 < ε) :
    ∃ (q : ℕ) (A : Finset GCell) (δ : ℝ), 0 < δ ∧
      (∀ c ∈ A, GlobalStops q c) ∧
      GlobalLocalCapture.side central inside ∩ Metric.ball p δ ⊆ interior (carrier A) ∧
      interior (carrier A) ⊆ GlobalLocalCapture.side central inside ∩ Metric.ball p ε ∧
      carrier A ⊆ Metric.ball p ε :=
  GlobalLocalCapture.both_sides_finite_patch_capture central hc inside p ε hε

example (q : ℕ) (A : Finset GCell) (hA : ∀ c ∈ A, GlobalStops q c)
    (x : stablePlane) (hx : x ∈ interior (carrier A)) :
    Finite (ConnectedComponents ↥((pathComponentIn (interior (carrier A)) x)ᶜ)) :=
  GlobalFiniteComponents.global_open_component_complement_connectedComponents_finite q A hA x hx

example (A : Finset GCell) (hA : ∀ c ∈ A, IsA3 c.1)
    (base : ↥(interior (carrier A))) :
    ∃ (n : ℕ) (loops : Fin n → Path base base),
      Function.Surjective
        (FreeGroup.lift (β := FundamentalGroup ↥(interior (carrier A)) base)
          (fun j => (Path.Homotopic.Quotient.mk (loops j) :
            FundamentalGroup ↥(interior (carrier A)) base))) :=
  GlobalArbitraryDepth.arbitrary_finite_open_union_pi1_generators A hA base
example (A : Finset GCell) (hA : ∀ c ∈ A, IsA3 c.1)
    (x : stablePlane) (hx : x ∈ interior (carrier A)) :
    Finite (ZerothHomotopy ↥((pathComponentIn (interior (carrier A)) x)ᶜ)) :=
  GlobalArbitraryDepth.arbitrary_open_component_complement_finite A hA x hx

example (A : Finset GCell) (x : stablePlane) :
    pathComponentIn (interior (carrier A)) x =
      interior (carrier (GlobalComponentSaturation.componentCells A x)) :=
  GlobalComponentSaturation.component_eq_whole_patch A x
end ExactGlobalConsumers

set_option Elab.async false
set_option maxHeartbeats 0
open Lean Elab Command in
run_cmd do
  let targets : List Name := [
    `RauzyN4.GlobalPairEmbedding.root_pair_integer_certificate,
    `RauzyN4.GlobalPairEmbedding.root_pair_whole_descendant_binding,
    `RauzyN4.GlobalPairEmbedding.global_pair_singleton_or_coembedded,
    `RauzyN4.GlobalPairEmbedding.global_pair_compact_lpc,
    `RauzyN4.GlobalPairEmbedding.global_pair_open_components_finite,
    `RauzyN4.GlobalCellControl.globalCell_open_cut_simplyConnected,
    `RauzyN4.GlobalCellControl.globalCell_uniform_small_subpath_strip,
    `RauzyN4.GlobalSingleCellSegmentation.all_threshold_finite_cell_open_region_path_segmentation,
    `RauzyN4.GlobalOpenUnion.global_finite_open_union_pi1_generators,
    `RauzyN4.GlobalSafeRemainder.global_layer_non_invasion,
    `RauzyN4.GlobalSafeRemainder.actual_global_safe_remainder_eq,
    `RauzyN4.GlobalSafeRemainder.global_safe_remainder_pi1_generators,
    `RauzyN4.GlobalSafeRemainder.global_compact_buffer_cofinal,
    `RauzyN4.GlobalSafeRemainder.global_compact_core_with_fg_remainder,
    `RauzyN4.GlobalLayerControl.arbitrary_layerUnion_closed,
    `RauzyN4.GlobalLayerControl.global_layer_cover,
    `RauzyN4.GlobalLayerControl.all_global_sources_near_point,
    `RauzyN4.GlobalLayerControl.global_layer_hit_iff,
    `RauzyN4.GlobalSafeRemainder.refinedCells_refining_cover,
    `RauzyN4.GlobalSafeRemainder.safeCore_monotone,
    `RauzyN4.GlobalLocalCapture.cells_meeting_compact_finite,
    `RauzyN4.GlobalLocalCapture.hit_sources_finite,
    `RauzyN4.GlobalLocalCapture.side_source_allowed,
    `RauzyN4.GlobalLocalCapture.localPatch_interior_subset_side,
    `RauzyN4.GlobalLocalCapture.both_sides_finite_patch_capture,
    `RauzyN4.GlobalLocalCapture.both_sides_compact_fg_captures,
    `RauzyN4.GlobalFiniteComponents.global_open_patch_components_finite,
    `RauzyN4.GlobalFiniteComponents.outerPiece_pathConnected,
    `RauzyN4.GlobalFiniteComponents.global_open_patch_complement_components_finite,
    `RauzyN4.GlobalFiniteComponents.finite_complement_of_pathComponent,
    `RauzyN4.GlobalFiniteComponents.global_open_component_complement_finite,
    `RauzyN4.GlobalFiniteComponents.global_open_component_isOpen,
    `RauzyN4.GlobalFiniteComponents.global_open_component_complement_connectedComponents_finite,
    `RauzyN4.GlobalArbitraryDepth.arbitrary_whole_refinement_eq,
    `RauzyN4.GlobalArbitraryDepth.arbitrary_finite_open_union_pi1_generators,
    `RauzyN4.GlobalArbitraryDepth.arbitrary_open_patch_complement_finite,
    `RauzyN4.GlobalArbitraryDepth.arbitrary_open_component_complement_finite,
    `RauzyN4.GlobalComponentSaturation.component_eq_whole_patch,
    `RauzyN4.GlobalComponentSaturation.actual_component_compact_core_with_fg_remainder]
  let env ← getEnv
  for target in targets do
    let some ci := env.find? target | throwError "MISSING_GLOBAL_TARGET {target}"
    unless ci.isTheorem do throwError "GLOBAL_TARGET_NOT_THEOREM {target}"
    if ci.isUnsafe then throwError "UNSAFE_GLOBAL_TARGET {target}"
    let axs ← Lean.collectAxioms target
    for ax in axs do
      unless ax == `propext || ax == `Classical.choice || ax == `Quot.sound do
        throwError "UNPAID_GLOBAL_AXIOM {target}: {ax}"
    logInfo m!"GLOBAL_TARGET_ACCEPTED {target} :: {axs.toList}"
  logInfo m!"GLOBAL_TARGET_TOTAL {targets.length}"

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let prefixes : List String := ["RauzyN4.GlobalPairEmbedding.","RauzyN4.GlobalCellControl.",
    "RauzyN4.GlobalArbitraryEndpointSegmentation.","RauzyN4.GlobalSingleCellSegmentation.",
    "RauzyN4.GlobalOpenUnion.","RauzyN4.GlobalSafeRemainder.","RauzyN4.GlobalLayerControl.",
    "RauzyN4.GlobalLocalCapture.","RauzyN4.GlobalFiniteComponents.","RauzyN4.GlobalArbitraryDepth.",
    "RauzyN4.GlobalComponentSaturation."]
  let mut checked : Nat := 0
  for (name,ci) in env.constants.toList do
    let text := name.toString
    if prefixes.any (fun p => p.isPrefixOf text) then
      if ci.isUnsafe || ci.isPartial then throwError "UNSAFE_OR_PARTIAL_GLOBAL_MATH {name}"
      checked := checked + 1
  logInfo m!"GLOBAL_MATH_PUBLIC_DECLARATIONS {checked}"
  logInfo "GLOBAL_UNSAFE_OR_PARTIAL_PUBLIC_MATH 0"
