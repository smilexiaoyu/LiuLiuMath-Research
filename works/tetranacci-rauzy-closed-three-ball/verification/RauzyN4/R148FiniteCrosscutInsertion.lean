import RauzyN4.R148NestedCellRefinement
import RauzyN4.R148OriginalInteriorLeafStars
import RauzyN4.R148BoundaryJordanEnclosures
import RauzyN4.R148BoundaryFullJordanFrontier
import Mathlib.Topology.Order.DenselyOrdered

/-!
Actual finite crosscut insertion and whole-circle side capture.

This module proves the insertion part of the proposed synchronization route.
The input arcs are entire embedded paths, and their open parameter images
avoid the entire old seam and the entire carriers of the other paths.  The
result is one extension with its precise new seam set.  No common refinement
of independently drawn trees is used.

A circle may cross the parent circle.  For side capture it is enough that
the intersection of the WHOLE new circle with the closed parent lies in the
new seam.  Its outside-parent parameter segments need not be inserted.

This module does not construct the finite-intersection approximation or the
finite parameter decomposition of an arbitrary circle.  It therefore does
not assert the still pending unconditional compact-pair separation theorem.
Source is staging only; no native elaboration is claimed.
-/
noncomputable section
open Set Topology
open DifferentialGeometry.Topology
namespace RauzyN4.R148FiniteCrosscutInsertion
open R148FiniteJordanProtection R148ProtectedJordanSubdivision
open R148PointSeparatingSubdivision R148ClosedSplitGeometry R148CellBridges
open R148JordanRefinementTree R148NestedCellRefinement R148OriginalInteriorLeafStars
open R148ProtectedFreeLoops R148ProtectedLoopCompactness R148LoopOscillationEnergy
open R148BoundaryProtectedMinimizer R148ProtectedCyclicReduction R148CyclicLoopCircle
open R148BoundaryEssentialCircles R148BoundaryJordanEnclosures
open R148BoundaryFullJordanFrontier
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option maxRecDepth 4000

/-- A concrete embedded path, without an assumed parent or an assumed cut. -/
structure SeamArc where
  a : BoundarySpace
  b : BoundarySpace
  distinct : a ≠ b
  path : Path a b
  embedded : IsClosedEmbedding path

namespace SeamArc

def interior (A : SeamArc) : Set BoundarySpace :=
  A.path '' Ioo (0 : unitInterval) 1

theorem interior_subset_range (A : SeamArc) : A.interior ⊆ range A.path := by
  rintro x ⟨t,_,rfl⟩
  exact mem_range_self t

theorem interior_nonempty (A : SeamArc) : A.interior.Nonempty := by
  let t : unitInterval := ⟨1/2,by norm_num⟩
  refine ⟨A.path t,t,?_,rfl⟩
  constructor
  · change (0 : ℝ) < 1/2
    norm_num
  · change (1/2 : ℝ) < 1
    norm_num

theorem interior_preconnected (A : SeamArc) : _root_.IsPreconnected A.interior :=
  isPreconnected_Ioo.image A.path A.path.continuous.continuousOn

/-- Both actual endpoints, not just an interior sample, are captured by
the closure of the entire open parameter image. -/
theorem range_subset_closure_interior (A : SeamArc) :
    range A.path ⊆ closure A.interior := by
  have h01 : (0 : unitInterval) ≠ 1 := by
    intro h
    have he := congrArg (fun t : unitInterval => (t : ℝ)) h
    norm_num at he
  have hd : Dense (Ioo (0 : unitInterval) 1) := by
    rw [dense_iff_closure_eq,closure_Ioo h01,←unitInterval.univ_eq_Icc]
  exact A.path.continuous.range_subset_closure_image_dense hd

theorem mem_interior_of_nonendpoint (A : SeamArc) (t : unitInterval)
    (h0 : t ≠ 0) (h1 : t ≠ 1) : A.path t ∈ A.interior := by
  refine ⟨t,⟨?_,?_⟩,rfl⟩
  · exact lt_of_le_of_ne (show (0 : unitInterval) ≤ t from bot_le) h0.symm
  · exact lt_of_le_of_ne (show t ≤ (1 : unitInterval) from le_top) h1

end SeamArc

/-- A nonempty connected WHOLE set which avoids the old seam lies in one
actual open leaf.  This is an induction on the actual binary partition. -/
theorem preconnected_subset_leaf_inside {P : Cell} (T : Refinement P)
    (K : Set BoundarySpace) (hK : _root_.IsPreconnected K) (hne : K.Nonempty)
    (hKP : K ⊆ P.closed \ T.seams) :
    ∃ E ∈ T.leaves, K ⊆ E.inside := by
  induction T with
  | leaf P =>
    refine ⟨P,by simp [Refinement.leaves],?_⟩
    intro x hx
    obtain ⟨E,hE,hxE⟩ := (Refinement.residual_cover (.leaf P) x).mp (hKP hx)
    have he : E = P := List.mem_singleton.mp hE
    exact he ▸ hxE
  | @node Q S L R ihL ihR =>
    have hsub : K ⊆ S.left.inside ∪ S.right.inside := by
      intro x hx
      have hp := hKP hx
      have hc : x ∉ range S.cut := fun h => hp.2 (Or.inl h)
      have hi : x ∈ Q.inside := by
        rcases (closure_eq_self_union_frontier (s := Q.inside)).subset hp.1 with hi | hf
        · exact hi
        · exact False.elim (hp.2
            ((Refinement.node S L R).circle_subset_seams (Q.inside_frontier ▸ hf)))
      exact S.residual.subset ⟨hi,hc⟩
    rcases hK.subset_or_subset S.left.inside_open S.right.inside_open
      S.child_disjoint hsub with hl | hr
    · obtain ⟨E,hE,hKE⟩ := ihL (by
        intro x hx
        exact ⟨subset_closure (hl hx),fun hs => (hKP hx).2 (Or.inr (Or.inl hs))⟩)
      exact ⟨E,List.mem_append.mpr (Or.inl hE),hKE⟩
    · obtain ⟨E,hE,hKE⟩ := ihR (by
        intro x hx
        exact ⟨subset_closure (hr hx),fun hs => (hKP hx).2 (Or.inr (Or.inr hs))⟩)
      exact ⟨E,List.mem_append.mpr (Or.inr hE),hKE⟩

/-- The actual substituted subtree seam is retained in the whole graft. -/
theorem graft_subtree_seams {P : Cell} (T : Refinement P)
    (f : ∀ E : Cell, Refinement E) {E : Cell} (hE : E ∈ T.leaves) :
    (f E).seams ⊆ (T.graft f).seams := by
  induction T with
  | leaf P =>
    have he : E = P := List.mem_singleton.mp hE
    subst E
    exact Subset.rfl
  | node S L R ihL ihR =>
    rcases List.mem_append.mp hE with hl | hr
    · exact (ihL hl).trans (subset_union_left.trans subset_union_right)
    · exact (ihR hr).trans (subset_union_right.trans subset_union_right)

theorem graft_seams_subset_union {P : Cell} (T : Refinement P)
    (f : ∀ E : Cell, Refinement E) (K : Set BoundarySpace)
    (hf : ∀ E, (f E).seams ⊆ range E.circle ∪ K) :
    (T.graft f).seams ⊆ T.seams ∪ K := by
  induction T with
  | leaf P => exact hf P
  | node S L R ihL ihR =>
    rintro x (hc | hl | hr)
    · exact Or.inl (Or.inl hc)
    · rcases ihL hl with ho | hk
      · exact Or.inl (Or.inr (Or.inl ho))
      · exact Or.inr hk
    · rcases ihR hr with ho | hk
      · exact Or.inl (Or.inr (Or.inr ho))
      · exact Or.inr hk

/-- Insert one prescribed WHOLE path into the unique current leaf containing
its open parameter image.  Endpoints may lie on any old seam, including old
vertices.  No new points outside the supplied carrier enter the skeleton. -/
theorem insert_seam_arc {P : Cell} (T : Refinement P) (A : SeamArc)
    (hAP : range A.path ⊆ P.closed)
    (ha : A.a ∈ T.seams) (hb : A.b ∈ T.seams)
    (havoid : Disjoint A.interior T.seams) :
    ∃ U : Refinement P, Refinement.Extends T U ∧
      U.seams = T.seams ∪ range A.path := by
  classical
  have hK : A.interior ⊆ P.closed \ T.seams := by
    intro x hx
    exact ⟨hAP (A.interior_subset_range hx),fun hs => disjoint_left.mp havoid hx hs⟩
  obtain ⟨E,hE,hIE⟩ := preconnected_subset_leaf_inside T A.interior
    A.interior_preconnected A.interior_nonempty hK
  have hAE : range A.path ⊆ E.closed :=
    A.range_subset_closure_interior.trans (closure_mono hIE)
  have haE : A.a ∈ E.closed := hAE ⟨0,A.path.source⟩
  have hbE : A.b ∈ E.closed := hAE ⟨1,A.path.target⟩
  have haI : A.a ∉ E.inside := fun h =>
    disjoint_left.mp (T.leaf_inside_disjoint_seams hE) h ha
  have hbI : A.b ∉ E.inside := fun h =>
    disjoint_left.mp (T.leaf_inside_disjoint_seams hE) h hb
  have haC : A.a ∈ range E.circle := by
    rcases (closure_eq_self_union_frontier (s := E.inside)).subset haE with hi | hf
    · exact False.elim (haI hi)
    · exact E.inside_frontier ▸ hf
  have hbC : A.b ∈ range E.circle := by
    rcases (closure_eq_self_union_frontier (s := E.inside)).subset hbE with hi | hf
    · exact False.elim (hbI hi)
    · exact E.inside_frontier ▸ hf
  have hmeet : range A.path ∩ range E.circle = {A.a,A.b} := by
    ext x
    constructor
    · rintro ⟨⟨t,rfl⟩,hc⟩
      by_cases h0 : t = 0
      · exact Or.inl (h0 ▸ A.path.source)
      by_cases h1 : t = 1
      · exact Or.inr (h1 ▸ A.path.target)
      exact False.elim (disjoint_left.mp (circle_not_inside E) hc
        (hIE (A.mem_interior_of_nonendpoint t h0 h1)))
    · rintro (rfl | rfl)
      · exact ⟨⟨0,A.path.source⟩,haC⟩
      · exact ⟨⟨1,A.path.target⟩,hbC⟩
  obtain ⟨S,hcut⟩ := binarySplit_of_crosscut E A.a A.b haC hbC A.distinct
    A.path A.embedded hAE hmeet
  let V : Refinement E := .node S (.leaf S.left) (.leaf S.right)
  have hV : V.seams = range E.circle ∪ range A.path := by
    change range S.cut ∪ (range S.left.circle ∪ range S.right.circle) = _
    rw [S.circle_union,hcut]
    ext x
    simp only [mem_union]
    tauto
  let f : ∀ F : Cell, Refinement F := fun F =>
    if h : F = E then h.symm ▸ V else .leaf F
  have hfE : f E = V := by simp only [f,dif_pos rfl]
  have hf (F : Cell) : (f F).seams ⊆ range F.circle ∪ range A.path := by
    by_cases h : F = E
    · subst F
      simpa only [hfE,hV] using
        (Subset.rfl : range E.circle ∪ range A.path ⊆ range E.circle ∪ range A.path)
    · simp only [f,dif_neg h,Refinement.seams]
      exact subset_union_left
  have hAU : range A.path ⊆ (T.graft f).seams := by
    apply Subset.trans _ (graft_subtree_seams T f hE)
    rw [hfE,hV]
    exact subset_union_right
  exact ⟨T.graft f,T.graft_extends f,Subset.antisymm
    (graft_seams_subset_union T f (range A.path) hf)
    (union_subset (T.seams_subset_graft f) hAU)⟩

def arcCarrier : List SeamArc → Set BoundarySpace
  | [] => ∅
  | A :: rest => range A.path ∪ arcCarrier rest

def Compatible (A B : SeamArc) : Prop :=
  Disjoint A.interior (range B.path) ∧ Disjoint B.interior (range A.path)

/-- A finite compatible family is inserted SEQUENTIALLY into current leaves.
All old seams survive, all new whole leaves refine old whole leaves, and the
precise added set is the union of complete path carriers. -/
theorem insert_finite_seam_arcs {P : Cell} (T : Refinement P) (arcs : List SeamArc)
    (harcs : ∀ A ∈ arcs, range A.path ⊆ P.closed ∧ A.a ∈ T.seams ∧
      A.b ∈ T.seams ∧ Disjoint A.interior T.seams)
    (hcompat : arcs.Pairwise Compatible) :
    ∃ U : Refinement P, Refinement.Extends T U ∧
      U.seams = T.seams ∪ arcCarrier arcs := by
  induction arcs generalizing T with
  | nil =>
    exact ⟨T,Refinement.extends_refl T,by simp [arcCarrier]⟩
  | cons A rest ih =>
    have hA := harcs A List.mem_cons_self
    obtain ⟨U,hTU,hU⟩ := insert_seam_arc T A hA.1 hA.2.1 hA.2.2.1 hA.2.2.2
    have hp := List.pairwise_cons.mp hcompat
    have hrest : ∀ B ∈ rest, range B.path ⊆ P.closed ∧ B.a ∈ U.seams ∧
        B.b ∈ U.seams ∧ Disjoint B.interior U.seams := by
      intro B hB
      have ho := harcs B (List.mem_cons_of_mem A hB)
      refine ⟨ho.1,hTU.1 ho.2.1,hTU.1 ho.2.2.1,disjoint_left.mpr ?_⟩
      intro x hx hs
      rw [hU] at hs
      rcases hs with hs | hs
      · exact disjoint_left.mp ho.2.2.2 hx hs
      · exact disjoint_left.mp (hp.1 B hB).2 hx hs
    obtain ⟨V,hUV,hV⟩ := ih U hrest hp.2
    refine ⟨V,Refinement.extends_trans hTU hUV,?_⟩
    rw [hV,hU]
    change (T.seams ∪ range A.path) ∪ arcCarrier rest =
      T.seams ∪ (range A.path ∪ arcCarrier rest)
    exact union_assoc _ _ _

/-- Each entire closed leaf lies in one closed circle side once the portion
of the whole circle in the closed parent is included in the actual seam. -/
theorem leaf_closed_circle_side {P : Cell} (T : Refinement P) (J : Cell)
    (hJ : range J.circle ∩ P.closed ⊆ T.seams)
    (F : Cell) (hF : F ∈ T.leaves) :
    F.closed ⊆ J.closed ∨ F.closed ⊆ J.insideᶜ := by
  have hsafe : F.inside ⊆ (range J.circle)ᶜ := by
    intro x hx hc
    exact disjoint_left.mp (T.leaf_inside_disjoint_seams hF) hx
      (hJ ⟨hc,T.leaf_closed_subset hF (subset_closure hx)⟩)
  rcases F.inside_pathConnected.isConnected.isPreconnected.subset_or_subset
    J.inside_open J.outside_open J.sides_disjoint
    (hsafe.trans J.sides_cover.symm.subset) with hi | ho
  · exact Or.inl (closure_mono hi)
  · apply Or.inr
    have h := closure_mono ho
    rwa [J.outside_closure] at h

/-- A fixed WHOLE subset of the open small side receives whole-leaf capture.
The set A can meet the parent circle and need not be contained in the parent. -/
theorem leaf_capture_inside_circle {P : Cell} (T : Refinement P) (J : Cell)
    (hJ : range J.circle ∩ P.closed ⊆ T.seams)
    (A O : Set BoundarySpace) (hAJ : A ⊆ J.inside) (hJO : J.closed ⊆ O) :
    ∀ F ∈ T.leaves, Disjoint F.closed A ∨ F.closed ⊆ O := by
  intro F hF
  rcases leaf_closed_circle_side T J hJ F hF with hi | ho
  · exact Or.inr (hi.trans hJO)
  · exact Or.inl (disjoint_left.mpr (fun x hx hA => ho hx (hAJ hA)))

theorem closedStar_capture_inside_circle {P : Cell} (T : Refinement P) (J : Cell)
    (hJ : range J.circle ∩ P.closed ⊆ T.seams)
    (N O : Set BoundarySpace) (hNJ : N ⊆ J.inside) (hJO : J.closed ⊆ O) :
    ∀ z ∈ N, closedStar T z ⊆ O := by
  intro z hz x hx
  obtain ⟨F,hF,hzF,hxF⟩ := hx
  rcases leaf_capture_inside_circle T J hJ N O hNJ hJO F hF with hd | ho
  · exact False.elim (disjoint_left.mp hd hzF hz)
  · exact ho hxF

/-- Finite inside-parent segments suffice.  The whole-circle certificate
includes old intersection vertices; outside-parent segments are skipped. -/
theorem insert_finite_circle_segments_and_capture {P : Cell} (T : Refinement P)
    (J : Cell) (arcs : List SeamArc)
    (harcs : ∀ A ∈ arcs, range A.path ⊆ P.closed ∧ A.a ∈ T.seams ∧
      A.b ∈ T.seams ∧ Disjoint A.interior T.seams)
    (hcompat : arcs.Pairwise Compatible)
    (hcover : range J.circle ∩ P.closed ⊆ T.seams ∪ arcCarrier arcs)
    (N O : Set BoundarySpace) (hNJ : N ⊆ J.inside) (hJO : J.closed ⊆ O) :
    ∃ U : Refinement P, Refinement.Extends T U ∧
      U.seams = T.seams ∪ arcCarrier arcs ∧
      ∀ z ∈ N, closedStar U z ⊆ O := by
  obtain ⟨U,hTU,hU⟩ := insert_finite_seam_arcs T arcs harcs hcompat
  exact ⟨U,hTU,hU,closedStar_capture_inside_circle U J
    (hU.symm ▸ hcover) N O hNJ hJO⟩

/-- Strict open-side containment follows from the common outside point.
It is stronger than merely capturing the two closures. -/
theorem inside_subset_of_circle_subset_closed (J E : Cell)
    (hJE : range J.circle ⊆ E.closed) (q : BoundarySpace)
    (hqJ : q ∈ J.outside) (hqE : q ∈ E.outside) :
    J.inside ⊆ E.inside := by
  have hsafe : E.outside ⊆ (range J.circle)ᶜ := by
    intro x hx hc
    have hn : x ∈ E.closedᶜ := by rwa [closed_compl E]
    exact hn (hJE hc)
  have hEO : E.outside ⊆ J.outside := by
    rcases E.outside_pathConnected.isConnected.isPreconnected.subset_or_subset
      J.inside_open J.outside_open J.sides_disjoint
      (hsafe.trans J.sides_cover.symm.subset) with hi | ho
    · exact False.elim (disjoint_left.mp J.sides_disjoint (hi hqE) hqJ)
    · exact ho
  have hcl : E.insideᶜ ⊆ J.insideᶜ := by
    simpa only [E.outside_closure,J.outside_closure] using closure_mono hEO
  exact compl_subset_compl.mp hcl

/-- The zero/one seam-intersection leaf branch only needs a fixed OPEN kernel.
No assertion that the neighboring leaves avoid D.circle is made. -/
theorem isolate_fixed_open_kernel {P : Cell} (T : Refinement P)
    (E J D : Cell) (hE : E ∈ T.leaves)
    (hJE : range J.circle ⊆ E.closed) (q : BoundarySpace)
    (hqJ : q ∈ J.outside) (hqE : q ∈ E.outside)
    (hDJ : D.closed ⊆ J.inside) (O : Set BoundarySpace) (hDO : D.closed ⊆ O) :
    ∃ U : Refinement P, Refinement.Extends T U ∧
      ∀ z ∈ D.inside, closedStar U z ⊆ O := by
  have hDE : D.closed ⊆ E.inside :=
    hDJ.trans (inside_subset_of_circle_subset_closed J E hJE q hqJ hqE)
  obtain ⟨U,hTU,hD,_⟩ := isolate_inside_current_leaf T E D hE hDE
  refine ⟨U,hTU,?_⟩
  intro z hz
  rw [closedStar_eq_leaf U hD hz]
  exact hDO

/-- If the whole circle avoids the parent's open inside, and its small open
side meets the CLOSED parent, the whole parent is already in the small side
closure.  The witness is allowed to lie on the parent circle. -/
theorem parent_closed_subset_of_inside_disjoint_circle (P J : Cell)
    (havoid : Disjoint P.inside (range J.circle))
    (p : BoundarySpace) (hpP : p ∈ P.closed) (hpJ : p ∈ J.inside) :
    P.closed ⊆ J.closed := by
  have hsafe : P.inside ⊆ (range J.circle)ᶜ :=
    fun x hx hc => disjoint_left.mp havoid hx hc
  rcases P.inside_pathConnected.isConnected.isPreconnected.subset_or_subset
    J.inside_open J.outside_open J.sides_disjoint
    (hsafe.trans J.sides_cover.symm.subset) with hi | ho
  · exact closure_mono hi
  · have hcl : P.closed ⊆ J.insideᶜ := by
      change closure P.inside ⊆ J.insideᶜ
      have h := closure_mono ho
      rwa [J.outside_closure] at h
    exact False.elim (hcl hpP hpJ)

/-- The variational extraction stays in the SAME compact carrier.  Filled
nullhomotopy is inherited from the ENTIRE carrier inclusion, not inferred
from the vanishing class of one chosen loop. -/
theorem extract_protected_embedded_circle
    (K U : Set BoundarySpace) (hK : IsCompact K) (hU : IsOpen U)
    (p : BoundarySpace) (hKU : K ⊆ U \ {p})
    (initial : ClosedLoop K) (hn : realizedClass hKU initial ≠ 0)
    (hnull : (carrierInclusion (hKU.trans sdiff_subset) : C(K,U)).Nullhomotopic) :
    ∃ j : C(loopCircle,(U \ {p} : Set BoundarySpace)),
      IsClosedEmbedding ((singularSubspaceInclusion (U \ {p})).comp j) ∧
      range ((singularSubspaceInclusion (U \ {p})).comp j) ⊆ K ∧
      integralSingularHomologyMap 1 j ≠ 0 ∧
      ((ContinuousMap.inclusion (show U \ {p} ⊆ U from sdiff_subset)).comp j).Nullhomotopic := by
  obtain ⟨M,g,_,hg,hgn,hmin⟩ := exists_least_oscillation_loop hK
    (hU.sdiff isClosed_singleton) hKU initial hn
  have hc : CyclicNonReturning g := minimizer_cyclic hKU M g hg hgn hmin
  have hx : ∃ t : unitInterval, g.val 0 ≠ g.val t := by
    by_contra h
    push_neg at h
    have hz : loopClass g = 0 := loopClass_zero_of_constant g (fun t => (h t).symm)
    apply hgn
    rw [realizedClass,loopClass_map,hz,map_zero]
  obtain ⟨t,ht⟩ := hx
  obtain ⟨j,hj,himage⟩ := cyclic_loop_image_circle g hc t ht
  let J := (carrierInclusion hKU).comp j
  have hJ : IsClosedEmbedding J :=
    IsClosedEmbedding.of_continuous_injective_isClosedMap J.continuous
      (by
        intro a b h
        apply hj.injective
        apply Subtype.ext
        exact congrArg (fun x : (U \ {p} : Set BoundarySpace) => x.val) h)
      J.continuous.isClosedMap
  have hJn : integralSingularHomologyMap 1 J ≠ 0 :=
    embedded_circle_map_nonzero hKU g hgn j hj himage
  have hJnull :
      ((ContinuousMap.inclusion (show U \ {p} ⊆ U from sdiff_subset)).comp J).Nullhomotopic := by
    have he : ((ContinuousMap.inclusion (show U \ {p} ⊆ U from sdiff_subset)).comp J) =
        (carrierInclusion (hKU.trans sdiff_subset)).comp j := by ext s; rfl
    rw [he]
    exact hnull.comp_left j
  refine ⟨J,original_boundary_circle_embedding U p J hJ,?_,hJn,hJnull⟩
  rintro x ⟨s,rfl⟩
  exact (j s).property

/-- A genuine nonzero deleted-region class, killed by the actual filling
inclusion, builds all Cell fields and captures an ENTIRE connected inner
Cell.  No primitive winding coefficient or disk recognition is assumed. -/
theorem cell_from_essential_buffered_circle
    (U : Set BoundarySpace) (hU : IsOpen U) (hproper : U ≠ univ)
    (p : BoundarySpace) (hpU : p ∈ U)
    (j : C(loopCircle,(U \ {p} : Set BoundarySpace)))
    (hj : IsClosedEmbedding ((singularSubspaceInclusion (U \ {p})).comp j))
    (hn : integralSingularHomologyMap 1 j ≠ 0)
    (hz : integralSingularHomologyMap 1
      ((ContinuousMap.inclusion (show U \ {p} ⊆ U from sdiff_subset)).comp j) = 0)
    (D : Cell) (hpD : p ∈ D.inside)
    (havoid : Disjoint (range ((singularSubspaceInclusion (U \ {p})).comp j)) D.closed) :
    ∃ J : Cell, J.circle = (singularSubspaceInclusion (U \ {p})).comp j ∧
      p ∈ J.inside ∧ J.closed ⊆ U ∧ D.closed ⊆ J.inside := by
  let circle := (singularSubspaceInclusion (U \ {p})).comp j
  obtain ⟨data⟩ := essential_circle_carrier_data U hU ⟨p,hpU⟩ j hn hz
  have hF : IsClosed (range circle) := (isCompact_range circle.continuous).isClosed
  obtain ⟨q,hq⟩ := (ne_univ_iff_exists_notMem U).mp hproper
  have hqcl : q ∉ closure data.domain := fun h => hq (data.domain_closure_subset h)
  have hfront : frontier data.domain = range circle := frontier_eq_circle circle hj
    data.domain (data.domain_isOpen hF) (data.domain_frontier_subset hF)
    p q data.center_mem_domain hqcl
  obtain ⟨J,hJV,hJcircle⟩ := cell_of_open_side circle hj data.domain
    (data.domain_isOpen hF) (data.domain_isPathConnected hF) hfront q hqcl
  have hDdomain : D.closed ⊆ data.domain :=
    D.closed_preconnected.subset_connectedComponentIn (subset_closure hpD)
      (fun x hx hc => disjoint_left.mp havoid hc hx)
  refine ⟨J,hJcircle,hJV.symm ▸ data.center_mem_domain,?_,?_⟩
  · have he : J.closed = closure data.domain := congrArg closure hJV
    exact he.symm ▸ data.domain_closure_subset
  · exact hJV.symm ▸ hDdomain

/-- The exact annular-carrier bridge needed after finite-seam approximation.
Nonzero class and the WHOLE carrier nullhomotopy are both explicit genuine
maps.  Every point of D.closed lies on the small side, and finite seam
intersection survives because the extracted circle adds no carrier points.

This is a support theorem, not existence of the approximation certificate.
The latter still has to be constructed from the current finite tree. -/
theorem protected_circle_capturing_closed_cell {P : Cell} (T : Refinement P)
    (K U : Set BoundarySpace) (hK : IsCompact K) (hU : IsOpen U)
    (hproper : U ≠ univ) (p : BoundarySpace) (hpU : p ∈ U)
    (hKU : K ⊆ U \ {p}) (initial : ClosedLoop K)
    (hn : realizedClass hKU initial ≠ 0)
    (hnull : (carrierInclusion (hKU.trans sdiff_subset) : C(K,U)).Nullhomotopic)
    (D : Cell) (hpD : p ∈ D.inside) (hKD : Disjoint K D.closed)
    (hfinite : (K ∩ T.seams).Finite) :
    ∃ J : Cell, p ∈ J.inside ∧ J.closed ⊆ U ∧ D.closed ⊆ J.inside ∧
      range J.circle ⊆ K ∧ (range J.circle ∩ T.seams).Finite := by
  obtain ⟨j,hj,hjK,hjn,hjnull⟩ := extract_protected_embedded_circle
    K U hK hU p hKU initial hn hnull
  have hjz := integralSingularHomologyMap_nullhomotopic 1 one_ne_zero hjnull
  obtain ⟨J,hJcircle,hpJ,hJU,hDJ⟩ := cell_from_essential_buffered_circle
    U hU hproper p hpU j hj hjn hjz D hpD (hKD.mono_left hjK)
  have hJK : range J.circle ⊆ K := hJcircle.symm ▸ hjK
  exact ⟨J,hpJ,hJU,hDJ,hJK,hfinite.subset (fun x hx => ⟨hJK hx.1,hx.2⟩)⟩

end RauzyN4.R148FiniteCrosscutInsertion
