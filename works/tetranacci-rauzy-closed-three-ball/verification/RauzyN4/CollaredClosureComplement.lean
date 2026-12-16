import RauzyN4.RelativeRegularClosedCover
import RauzyN4.TerminalCollaredCover

/-!
A connected open exterior remains path connected after adjoining its actual
collared boundary.  The proof uses the same collar and its continuous
retraction; no local path connectedness of the ambient closed end is assumed.
-/

noncomputable section

open Set Topology DifferentialGeometry.Topology

namespace RauzyN4.CollaredClosureComplement

open TerminalCollarPrimitives

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
  [PathConnectedSpace S] {e : S → X}

/-- For a regular closed core with an actual two-sided boundary collar, a
path-connected complement has path-connected closure. -/
theorem isPathConnected_closure_compl (c : ThreeManifold.TwoSidedCollar e)
    {P : Set X} (hP : closure (interior P) = P)
    (hfront : frontier P = Set.range e) (hcomp : IsPathConnected Pᶜ) :
    IsPathConnected (closure Pᶜ) := by
  classical
  let Q := closure Pᶜ
  obtain ⟨hcover, hmeet, hPcl, hQcl⟩ :=
    RelativeRegularClosedCover.closure_compl_cover hP
  have hmeet' : P ∩ Q = Set.range e := hmeet.trans hfront
  have hQP : Q ∪ P = univ := (union_comm Q P).trans hcover
  have hQfront : frontier Q = Set.range e :=
    (frontier_eq_inter_of_closure_sdiff_eq hQP hQcl hPcl).trans
      ((inter_comm Q P).trans hmeet')
  have hQi : interior Q = Pᶜ :=
    interior_eq_compl_of_closure_sdiff_eq hQP hPcl
  obtain ⟨d, _, hdP, hdQ, _, _⟩ :=
    TerminalCollaredCover.exists_open_cover_of_closed_cover c hcover hmeet' hPcl hQcl
  have hR : IsPathConnected d.reverse.range :=
    isPathConnected_range d.reverse.isOpenEmbedding_toFun.continuous
  let s : S := Classical.arbitrary S
  have hpos : d.toFun (s, 1) ∈ Pᶜ := by
    intro hx
    have hle : (1 : ℝ) ≤ 0 := (hdP (s, 1)).mp hx
    norm_num at hle
  have hposR : d.toFun (s, 1) ∈ d.reverse.range := by
    refine ⟨(s, -1), ?_⟩
    change d.toFun (s, -(-1 : ℝ)) = d.toFun (s, 1)
    norm_num
  have hW : IsPathConnected (domainNeighborhood d.reverse Q) := by
    change IsPathConnected (interior Q ∪ d.reverse.range)
    rw [hQi]
    exact hcomp.union hR ⟨d.toFun (s, 1), hpos, hposR⟩
  letI : PathConnectedSpace (domainNeighborhood d.reverse Q) :=
    isPathConnected_iff_pathConnectedSpace.mp hW
  have hQc : IsClosed Q := isClosed_closure
  letI : PathConnectedSpace Q :=
    (domainRetraction_leftInverse d.reverse hQc hQfront.subset hdQ).surjective.pathConnectedSpace
      (domainRetraction d.reverse hdQ).continuous
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance

end RauzyN4.CollaredClosureComplement
