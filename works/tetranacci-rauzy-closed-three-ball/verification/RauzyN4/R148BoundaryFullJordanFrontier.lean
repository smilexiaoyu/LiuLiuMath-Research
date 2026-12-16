import RauzyN4.R148BoundaryArcNonseparation
import RauzyN4.R148BoundaryJordanEnclosures
import RauzyN4.R148MinimalSeparatorFrontiers

/-! Proper compact subsets of the actual circle cannot carry the frontier
of a region with genuine interior and exterior. Hence AU's FRONTIER
CONTAINMENT upgrades to EQUALITY for its SAME circle. No disk is assumed. -/
noncomputable section
open Set Topology Filter CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology
namespace RauzyN4.R148BoundaryFullJordanFrontier
open R148BoundaryArcNonseparation R148BoundaryJordanEnclosures
open R148MinimalSeparatorFrontiers
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- If there are real points on both open sides, a frontier contained in a
circle must be the ENTIRE circle. This is not planar Jordan theory. -/
theorem frontier_eq_circle (j : C(loopCircle,BoundarySpace)) (hj : IsClosedEmbedding j)
    (V : Set BoundarySpace) (hV : IsOpen V) (hfront : frontier V ⊆ range j)
    (p q : BoundarySpace) (hp : p ∈ V) (hq : q ∉ closure V) :
    frontier V = range j := by
  letI := boundarySpace_compactSpace
  letI := boundarySpace_locallyPathConnectedSpace
  by_contra hne
  have hpF : p ∉ frontier V := by
    rw [frontier, hV.interior_eq]
    exact fun h => h.2 hp
  have hqF : q ∉ frontier V := fun h => hq (frontier_subset_closure h)
  have hpath := proper_compact_circle_subset_avoiding_paths j hj (frontier V)
    isClosed_frontier.isCompact hfront hne p q hpF hqF
  have hsep := separates_frontier_of_open hV
    (singleton_subset_iff.mpr hp) (singleton_subset_iff.mpr hq)
  exact hsep.not_mem_connectedComponentIn (mem_singleton p) (mem_singleton q)
    ((isPreconnected_range hpath.somePath.continuous).subset_connectedComponentIn
      ⟨0,hpath.somePath.source⟩ (range_subset_iff.mpr hpath.somePath_mem)
      ⟨1,hpath.somePath.target⟩)

/-- Every complementary component with another component present has full
circle frontier. The complement is not yet asserted to have only two components. -/
theorem component_frontier_eq_circle (j : C(loopCircle,BoundarySpace))
    (hj : IsClosedEmbedding j) (p q : BoundarySpace) (hp : p ∉ range j)
    (hq : q ∉ range j) (hqp : q ∉ connectedComponentIn (range j)ᶜ p) :
    frontier (connectedComponentIn (range j)ᶜ p) = range j := by
  letI := boundarySpace_locallyPathConnectedSpace
  have hc : IsClosed (range j) := (isCompact_range j.continuous).isClosed
  have hV : IsOpen (connectedComponentIn (range j)ᶜ p) := hc.isOpen_compl.connectedComponentIn
  have hfront : frontier (connectedComponentIn (range j)ᶜ p) ⊆ range j := by
    have h := frontier_connectedComponentIn_subset (range j)ᶜ p
    rw [frontier_compl] at h
    exact h.trans hc.frontier_subset
  have hqcl : q ∉ closure (connectedComponentIn (range j)ᶜ p) := by
    intro h
    apply hqp
    rw [← closure_connectedComponentIn_inter (range j)ᶜ p]
    exact ⟨h,hq⟩
  exact frontier_eq_circle j hj _ hV hfront p q (mem_connectedComponentIn hp) hqcl

/-- The precise AU point-neighborhood conclusion, now with the SAME circle
as the full frontier. All source parameters remain proved original objects. -/
theorem exists_original_jordan_full_frontier_domain (p : BoundarySpace)
    (O : Set BoundarySpace) (hO : O ∈ 𝓝 p) :
    ∃ (U : Set BoundarySpace) (j : C(loopCircle,(U \ {p} : Set BoundarySpace)))
      (V : Set BoundarySpace),
      IsOpen U ∧ p ∈ U ∧ U ⊆ O ∧ U ≠ univ ∧
      IsClosedEmbedding ((singularSubspaceInclusion (U \ {p})).comp j) ∧
      range ((singularSubspaceInclusion (U \ {p})).comp j) ⊆ O \ {p} ∧
      integralSingularHomologyMap 1 j ≠ 0 ∧
      ((ContinuousMap.inclusion (show U \ {p} ⊆ U from sdiff_subset)).comp j).Nullhomotopic ∧
      V = connectedComponentIn (range ((singularSubspaceInclusion (U \ {p})).comp j))ᶜ p ∧
      IsOpen V ∧ p ∈ V ∧ IsPathConnected V ∧ IsCompact (closure V) ∧ closure V ⊆ U ∧
      frontier V = range ((singularSubspaceInclusion (U \ {p})).comp j) ∧
      ∀ q ∉ O, ∀ β : Path p q, ∃ t : unitInterval,
        β t ∈ range ((singularSubspaceInclusion (U \ {p})).comp j) := by
  obtain ⟨U,j,V,hU,hp,hUO,hpr,hj,hjO,hn,hh,hdef,hV,hpV,hVc,hVk,hVU,hfront,hblock⟩ :=
    exists_original_jordan_enclosed_domain p O hO
  obtain ⟨q,hq⟩ := (ne_univ_iff_exists_notMem U).mp hpr
  have hqcl : q ∉ closure V := fun h => hq (hVU h)
  exact ⟨U,j,V,hU,hp,hUO,hpr,hj,hjO,hn,hh,hdef,hV,hpV,hVc,hVk,hVU,
    frontier_eq_circle _ hj V hV hfront p q hpV hqcl,hblock⟩

end RauzyN4.R148BoundaryFullJordanFrontier
