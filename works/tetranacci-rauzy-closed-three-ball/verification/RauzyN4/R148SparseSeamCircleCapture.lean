import RauzyN4.R148FiniteCrosscutInsertion
import RauzyN4.R148ClosedStarNeighborhoods
import RauzyN4.CirclePunctures

/-!
The zero/one old-seam intersection cases for an ACTUAL embedded circle.
The circle with one point removed is connected and dense in its whole
carrier.  It lies in one current open leaf or in the parent outside.
The common outside witness then gives whole-inner-Cell capture by a
compatible refinement, including at old vertices.  No chart or mesh is used.
-/

noncomputable section
open Set Topology
open DifferentialGeometry.Topology

namespace RauzyN4.R148SparseSeamCircleCapture

open R148FiniteJordanProtection R148JordanRefinementTree
open R148FiniteCrosscutInsertion R148CellBridges
open R148NestedCellRefinement R148ClosedStarNeighborhoods R148OriginalInteriorLeafStars

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000

theorem circle_puncture_pathConnected (J : Cell) (a : BoundarySpace) :
    IsPathConnected (range J.circle \ {a}) := by
  let e : loopCircle ≃ₜ Circle := AddCircle.homeomorphCircle (by norm_num)
  let f : C(Circle,BoundarySpace) := J.circle.comp (e.symm : C(Circle,loopCircle))
  have hr : range f = range J.circle := by
    ext x
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨e.symm t,rfl⟩
    · rintro ⟨t,rfl⟩
      exact ⟨e t,by simp [f]⟩
  rw [← hr]
  exact Noncut.circle_image_puncture f (J.embedded.injective.comp e.symm.injective) a

theorem circle_subset_closure_puncture (J : Cell) (a : BoundarySpace)
    (ha : a ∈ range J.circle) :
    range J.circle ⊆ closure (range J.circle \ {a}) := by
  obtain ⟨s,hs⟩ := ha
  let f : C(ℝ,BoundarySpace) := ⟨fun u => J.circle (s+(u:loopCircle)),
    J.circle.continuous.comp (continuous_const.add (AddCircle.continuous_mk' 1))⟩
  have hf0 : f 0 = a := by
    simpa only [f,ContinuousMap.coe_mk,AddCircle.coe_zero,add_zero] using hs
  have hsub : f '' Ioo (0 : ℝ) 1 ⊆ range J.circle \ {a} := by
    rintro x ⟨u,hu,rfl⟩
    refine ⟨⟨s+(u:loopCircle),rfl⟩,?_⟩
    intro hxa
    have hsu : s+(u:loopCircle) = s+((0:ℝ):loopCircle) :=
      J.embedded.injective (hxa.trans hf0.symm)
    have hcoe := add_left_cancel hsu
    have hu0 : u = 0 :=
      (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1:ℝ)) (a := 0)
        (by simpa using ⟨hu.1.le,hu.2⟩) (by norm_num)).mp hcoe
    exact hu.1.ne' hu0
  intro x hx
  obtain ⟨v,rfl⟩ := hx
  obtain ⟨u,hu,huv⟩ := AddCircle.eq_coe_Ico (v-s)
  have hfu : f u = J.circle v := by
    change J.circle (s+(u:loopCircle)) = J.circle v
    rw [huv]
    congr 1
    abel
  have hucl : u ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]
    exact ⟨hu.1,hu.2.le⟩
  have hh := image_closure_subset_closure_image f.continuous (mem_image_of_mem f hucl)
  exact (closure_mono hsub) (hfu ▸ hh)

/-- The sparse carrier is classified by actual current leaves.  Its dense
punctured carrier may be outside the mother and is never forced into it. -/
theorem sparse_circle_leaf_or_outside {P : Cell} (T : Refinement P) (J : Cell)
    (hsparse : (range J.circle ∩ T.seams).Subsingleton) :
    (∃ E ∈ T.leaves, range J.circle ⊆ E.closed) ∨
      range J.circle ⊆ closure P.outside := by
  classical
  obtain ⟨a,ha,hZA⟩ : ∃ a : BoundarySpace, a ∈ range J.circle ∧
      range J.circle ∩ T.seams ⊆ {a} := by
    by_cases hn : (range J.circle ∩ T.seams).Nonempty
    · obtain ⟨a,ha⟩ := hn
      exact ⟨a,ha.1,fun x hx => hsparse hx ha⟩
    · exact ⟨J.circle 0,mem_range_self 0,fun x hx => False.elim (hn ⟨x,hx⟩)⟩
  let K : Set BoundarySpace := range J.circle \ {a}
  have hKc : IsPathConnected K := circle_puncture_pathConnected J a
  have hKsafe : K ⊆ T.seamsᶜ := by
    intro x hx hxS
    exact hx.2 (hZA ⟨hx.1,hxS⟩)
  have hKcirc : K ⊆ (range P.circle)ᶜ :=
    fun x hx hxC => hKsafe hx (T.circle_subset_seams hxC)
  rcases hKc.isConnected.isPreconnected.subset_or_subset
    P.inside_open P.outside_open P.sides_disjoint
    (hKcirc.trans P.sides_cover.symm.subset) with hi | ho
  · obtain ⟨E,hE,hKE⟩ := preconnected_subset_leaf_inside T K
      hKc.isConnected.isPreconnected hKc.nonempty
      (fun x hx => ⟨subset_closure (hi hx),hKsafe hx⟩)
    exact Or.inl ⟨E,hE,(circle_subset_closure_puncture J a ha).trans (closure_mono hKE)⟩
  · exact Or.inr ((circle_subset_closure_puncture J a ha).trans (closure_mono ho))

/-- Actual compatible capture in both sparse cases.  The complete inner
closure lies on the small side, and only its OPEN inside indexes stars. -/
theorem sparse_circle_open_kernel_capture {P : Cell} (T : Refinement P)
    (J D : Cell) (p q : BoundarySpace) (O : Set BoundarySpace)
    (hsparse : (range J.circle ∩ T.seams).Subsingleton)
    (hpP : p ∈ P.closed) (hpD : p ∈ D.inside)
    (hqP : q ∈ P.outside) (hqJ : q ∈ J.outside)
    (hDJ : D.closed ⊆ J.inside) (hJO : J.closed ⊆ O) :
    ∃ U : Refinement P, Refinement.Extends T U ∧
      ∀ z ∈ D.inside, closedStar U z ⊆ O := by
  rcases sparse_circle_leaf_or_outside T J hsparse with hleaf | ho
  · obtain ⟨E,hE,hJE⟩ := hleaf
    have hqE : q ∈ E.outside := by
      rw [← closed_compl E]
      intro hq
      have hqC := T.leaf_closed_subset hE hq
      have hqN : q ∈ P.closedᶜ := by rwa [closed_compl P]
      exact hqN hqC
    exact isolate_fixed_open_kernel T E J D hE hJE q hqJ hqE hDJ O
      (hDJ.trans (subset_closure.trans hJO))
  · have havoid : Disjoint P.inside (range J.circle) := by
      apply disjoint_left.mpr
      intro x hx hc
      have hn := ho hc
      rw [P.outside_closure] at hn
      exact hn hx
    have hPC : P.closed ⊆ J.closed :=
      parent_closed_subset_of_inside_disjoint_circle P J havoid p hpP
        (hDJ (subset_closure hpD))
    exact ⟨T,Refinement.extends_refl T,
      fun z _ => (closedStar_subset_parent T z).trans (hPC.trans hJO)⟩

end RauzyN4.R148SparseSeamCircleCapture
