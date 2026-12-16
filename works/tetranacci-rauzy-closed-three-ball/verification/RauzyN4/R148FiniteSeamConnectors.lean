import RauzyN4.R148ExactCellSideAccess
import RauzyN4.R148JordanRefinementTree
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
Genuine small paths with only finitely many image points on an actual
current refinement's seams.

The closed current leaves are augmented by the actual parent outside Cell,
so the cover is of all BoundarySpace.  Nonincident closed Cells are excluded
by a finite intersection of their open complements.  For each incident
Cell, side-local M0 and exact prescribed-endpoint access join a nearby
closed-side point to the center.  All nonendpoint path values are in an
actual open side that avoids ALL the old seams.

There is no common-refinement, chart, disk, cap, mesh, or extra connector
hypothesis.  Only finite IMAGE intersection is asserted; the parameter
fiber of an allowed seam point need not be finite.

This new staging file is owned by the seam specialist; root alone performs
native validation.  No native write, Lean/build, or lease was used.
-/

noncomputable section

open Set Topology
open scoped unitInterval

namespace RauzyN4.R148FiniteSeamConnectors

open R148FiniteJordanProtection R148CellSideLocalM0 R148ExactCellSideAccess
open R148JordanRefinementTree

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000

local instance : DecidableEq Cell := Classical.decEq _

private theorem closed_eq_inside_union_circle (E : Cell) :
    E.closed = E.inside ∪ range E.circle := by
  rw [Cell.closed,closure_eq_self_union_frontier,E.inside_frontier]

/-- Side-local M0 also holds at an interior center, using the actual
ambient locally path connected basis inside the same supplied open set. -/
private theorem closed_center_controlled_neighborhood (E : Cell)
    (r : BoundarySpace) (hr : r ∈ E.closed) (W : Set BoundarySpace)
    (hW : IsOpen W) (hrW : r ∈ W) :
    ∃ A : Set BoundarySpace, IsOpen A ∧ r ∈ A ∧ A ⊆ W ∧
      ∀ x y : BoundarySpace, x ∈ E.inside ∩ A → y ∈ E.inside ∩ A →
        JoinedIn (E.inside ∩ W) x y := by
  letI := boundarySpace_locallyPathConnectedSpace
  rw [closed_eq_inside_union_circle] at hr
  rcases hr with hrI | hrC
  · obtain ⟨A,⟨hA,hrA,hAc⟩,hAW⟩ :=
      (isOpen_isPathConnected_basis r).mem_iff.mp
        ((E.inside_open.inter hW).mem_nhds ⟨hrI,hrW⟩)
    exact ⟨A,hA,hrA,hAW.trans inter_subset_right,
      fun x y hx hy => (hAc.joinedIn x hx.2 y hy.2).mono hAW⟩
  · exact exists_inside_controlled_neighborhood E r hrC W hW hrW

/-- Every actual closed-side point in an open patch accesses an interior
point in that same patch.  The endpoint is literal, including at old
vertices belonging to several different circles. -/
private theorem closed_point_access (E : Cell) (x : BoundarySpace)
    (hx : x ∈ E.closed) (A : Set BoundarySpace) (hA : IsOpen A) (hxA : x ∈ A) :
    ∃ a : BoundarySpace, a ∈ E.inside ∩ A ∧ ∃ α : Path x a,
      range α ⊆ A ∧ range α ⊆ E.inside ∪ {x} := by
  rw [closed_eq_inside_union_circle] at hx
  rcases hx with hxI | hxC
  · refine ⟨x,⟨hxI,hxA⟩,Path.refl x,?_,?_⟩
    · rw [Path.refl_range]
      exact singleton_subset_iff.mpr hxA
    · rw [Path.refl_range]
      exact subset_union_right
  · obtain ⟨a,ha,α,hαA,hαI,_⟩ := exists_inside_access_path E x hxC A hA hxA
    have haA : a ∈ A := hαA ⟨1,α.target⟩
    refine ⟨a,⟨ha,haA⟩,α,hαA,?_⟩
    rintro z ⟨t,rfl⟩
    by_cases ht : t = 0
    · exact Or.inr (by simpa only [ht,α.source,mem_singleton_iff])
    · exact Or.inl (hαI t ht)

/-- For one incident Cell, every nearby point of its WHOLE closed side
joins the center in W, with only its two endpoints outside that open side. -/
private theorem incident_cell_to_center (E : Cell) (r : BoundarySpace)
    (hr : r ∈ E.closed) (W : Set BoundarySpace) (hW : IsOpen W) (hrW : r ∈ W) :
    ∃ A : Set BoundarySpace, IsOpen A ∧ r ∈ A ∧ A ⊆ W ∧
      ∀ x : BoundarySpace, x ∈ E.closed ∩ A → ∃ γ : Path x r,
        range γ ⊆ W ∧ range γ ⊆ E.inside ∪ {x,r} := by
  obtain ⟨A,hA,hrA,hAW,hjoin⟩ := closed_center_controlled_neighborhood E r hr W hW hrW
  obtain ⟨b,hb,ρ,hρA,hρI⟩ := closed_point_access E r hr A hA hrA
  refine ⟨A,hA,hrA,hAW,?_⟩
  intro x hx
  obtain ⟨a,ha,α,hαA,hαI⟩ := closed_point_access E x hx.1 A hA hx.2
  have hab : JoinedIn (E.inside ∩ W) a b := hjoin a b ha hb
  let μ : Path a b := hab.somePath
  have hμ : range μ ⊆ E.inside ∩ W := range_subset_iff.mpr hab.somePath_mem
  let γ : Path x r := (α.trans μ).trans ρ.symm
  have hrange : range γ = (range α ∪ range μ) ∪ range ρ := by
    rw [Path.trans_range,Path.trans_range,Path.symm_range]
  refine ⟨γ,?_,?_⟩
  · rw [hrange]
    exact union_subset (union_subset (hαA.trans hAW) (hμ.trans inter_subset_right))
      (hρA.trans hAW)
  · rw [hrange]
    rintro z ((hzα | hzμ) | hzρ)
    · rcases hαI hzα with hzI | hzx
      · exact Or.inl hzI
      · exact Or.inr (Or.inl (mem_singleton_iff.mp hzx))
    · exact Or.inl (hμ hzμ).1
    · rcases hρI hzρ with hzI | hzr
      · exact Or.inl hzI
      · exact Or.inr (Or.inr (mem_singleton_iff.mp hzr))

/-- A nonincident whole closed Cell is excluded, not treated as an
incident side of one arbitrarily selected old circle. -/
private theorem cell_to_center_or_excluded (E : Cell) (r : BoundarySpace)
    (W : Set BoundarySpace) (hW : IsOpen W) (hrW : r ∈ W) :
    ∃ A : Set BoundarySpace, IsOpen A ∧ r ∈ A ∧ A ⊆ W ∧
      ∀ x : BoundarySpace, x ∈ E.closed ∩ A → ∃ γ : Path x r,
        range γ ⊆ W ∧ range γ ⊆ E.inside ∪ {x,r} := by
  by_cases hr : r ∈ E.closed
  · exact incident_cell_to_center E r hr W hW hrW
  · refine ⟨W ∩ E.closedᶜ,hW.inter E.closed_isClosed.isOpen_compl,
      ⟨hrW,hr⟩,inter_subset_left,?_⟩
    intro x hx
    exact False.elim (hx.2.2 hx.1)

/-- Private finite-cover gluing helper.  The public theorem below supplies
the actual current tree cover and proves all its open sides avoid seams. -/
private theorem finite_closed_side_cover_connectors (F : Finset Cell)
    (K : Set BoundarySpace)
    (hcover : ∀ x : BoundarySpace, ∃ E ∈ F, x ∈ E.closed)
    (havoid : ∀ E ∈ F, Disjoint E.inside K)
    (r : BoundarySpace) (W : Set BoundarySpace) (hW : IsOpen W) (hrW : r ∈ W) :
    ∃ L : Set BoundarySpace, IsOpen L ∧ r ∈ L ∧ L ⊆ W ∧
      ∀ x y : BoundarySpace, x ∈ L → y ∈ L → ∃ γ : Path x y,
        range γ ⊆ W ∧ range γ ∩ K ⊆ {x,r,y} := by
  classical
  choose A hA hrA hAW hpaths using
    (fun E : Cell => cell_to_center_or_excluded E r W hW hrW)
  let L : Set BoundarySpace := W ∩ ⋂ E ∈ F, A E
  have hL : IsOpen L := hW.inter (isOpen_biInter_finset (fun E _ => hA E))
  have hrL : r ∈ L := ⟨hrW,mem_iInter₂.mpr (fun E _ => hrA E)⟩
  have toCenter (x : BoundarySpace) (hx : x ∈ L) :
      ∃ γ : Path x r, range γ ⊆ W ∧ range γ ∩ K ⊆ {x,r} := by
    obtain ⟨E,hE,hxE⟩ := hcover x
    have hxA : x ∈ A E := mem_iInter₂.mp hx.2 E hE
    obtain ⟨γ,hγW,hγI⟩ := hpaths E x ⟨hxE,hxA⟩
    refine ⟨γ,hγW,?_⟩
    rintro z ⟨hzγ,hzK⟩
    rcases hγI hzγ with hzI | hz
    · exact False.elim (disjoint_left.mp (havoid E hE) hzI hzK)
    · exact hz
  refine ⟨L,hL,hrL,inter_subset_left,?_⟩
  intro x y hx hy
  obtain ⟨α,hαW,hαK⟩ := toCenter x hx
  obtain ⟨β,hβW,hβK⟩ := toCenter y hy
  let γ : Path x y := α.trans β.symm
  have hrange : range γ = range α ∪ range β := by
    rw [Path.trans_range,Path.symm_range]
  refine ⟨γ,?_,?_⟩
  · rw [hrange]
    exact union_subset hαW hβW
  · rw [hrange]
    rintro z ⟨hz,hzK⟩
    rcases hz with hzα | hzβ
    · have he := hαK ⟨hzα,hzK⟩
      simp only [mem_insert_iff,mem_singleton_iff] at he ⊢
      tauto
    · have he := hβK ⟨hzβ,hzK⟩
      simp only [mem_insert_iff,mem_singleton_iff] at he ⊢
      tauto

/-- The actual parent outside Cell is added to the current closed leaves.
This covers ALL BoundarySpace, including the original parent circle and
every point outside the parent's complete closed side. -/
private theorem augmented_closed_cover {P : Cell} (T : Refinement P)
    (x : BoundarySpace) :
    ∃ E ∈ insert (R148CellBridges.reverse P) T.leaves.toFinset, x ∈ E.closed := by
  classical
  by_cases hx : x ∈ P.closed
  · obtain ⟨E,hE,hxE⟩ := (T.closed_cover x).mp hx
    exact ⟨E,Finset.mem_insert_of_mem (List.mem_toFinset.mpr hE),hxE⟩
  · have hxO : x ∈ P.outside := by
      rw [← R148CellBridges.closed_compl P]
      exact hx
    refine ⟨R148CellBridges.reverse P,Finset.mem_insert_self _ _,?_⟩
    change x ∈ closure P.outside
    exact subset_closure hxO

/-- Every actual augmented OPEN side avoids the entire current seam set.
At a multiple-circle center this is stronger than avoiding one circle. -/
private theorem augmented_inside_disjoint_seams {P : Cell} (T : Refinement P)
    (E : Cell) (hE : E ∈ insert (R148CellBridges.reverse P) T.leaves.toFinset) :
    Disjoint E.inside T.seams := by
  classical
  rcases Finset.mem_insert.mp hE with hE | hE
  · subst E
    change Disjoint P.outside T.seams
    apply disjoint_left.mpr
    intro z hzO hzS
    have hzC := T.seams_subset_closed hzS
    change z ∈ closure P.inside at hzC
    rw [P.inside_closure] at hzC
    exact hzC hzO
  · exact T.leaf_inside_disjoint_seams (List.mem_toFinset.mp hE)

/-- For ANY center and actual current refinement, choose one open source
neighborhood before the pair of points.  The constructed whole-W path
meets the complete old seams only at the two endpoints and the center. -/
theorem exists_finite_seam_connector_neighborhood {P : Cell} (T : Refinement P)
    (r : BoundarySpace) (W : Set BoundarySpace) (hW : IsOpen W) (hrW : r ∈ W) :
    ∃ L : Set BoundarySpace, IsOpen L ∧ r ∈ L ∧ L ⊆ W ∧
      ∀ x y : BoundarySpace, x ∈ L → y ∈ L → ∃ γ : Path x y,
        range γ ⊆ W ∧ range γ ∩ T.seams ⊆ {x,r,y} := by
  classical
  exact finite_closed_side_cover_connectors
    (insert (R148CellBridges.reverse P) T.leaves.toFinset) T.seams
    (augmented_closed_cover T) (augmented_inside_disjoint_seams T) r W hW hrW

end RauzyN4.R148FiniteSeamConnectors
