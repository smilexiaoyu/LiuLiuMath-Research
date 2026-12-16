import RauzyN4.R148BoundaryCircleComponentBound
import RauzyN4.R148BoundaryFullJordanFrontier

/-! The actual Jordan enclosures have exactly two sides, with the same entire
circle as each frontier and no hidden complementary components. This is
intrinsic separation in BoundarySpace, NOT a disk or plane recognition claim. -/
noncomputable section
open Set Topology Filter CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology
namespace RauzyN4.R148BoundaryJordanTwoSides
open R148BoundaryCircleComponentBound R148BoundaryFullJordanFrontier
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

/-- Two distinguished actual components form the entire complement. -/
theorem two_sides (j : C(loopCircle,BoundarySpace)) (hj : IsClosedEmbedding j)
    (p q : BoundarySpace) (hp : p ∉ range j) (hq : q ∉ range j)
    (hqp : q ∉ connectedComponentIn (range j)ᶜ p) :
    let V := connectedComponentIn (range j)ᶜ p
    let W := connectedComponentIn (range j)ᶜ q
    IsOpen V ∧ IsOpen W ∧ p ∈ V ∧ q ∈ W ∧
      IsPathConnected V ∧ IsPathConnected W ∧ Disjoint V W ∧
      V ∪ W = (range j)ᶜ ∧ frontier V = range j ∧ frontier W = range j ∧
      closure V = Wᶜ ∧ closure W = Vᶜ ∧
      closure V ∩ closure W = range j ∧ closure V ∪ closure W = univ := by
  letI := boundarySpace_locallyPathConnectedSpace
  let V := connectedComponentIn (range j)ᶜ p
  let W := connectedComponentIn (range j)ᶜ q
  have hC : IsClosed (range j) := (isCompact_range j.continuous).isClosed
  have hV : IsOpen V := hC.isOpen_compl.connectedComponentIn
  have hW : IsOpen W := hC.isOpen_compl.connectedComponentIn
  have hpV : p ∈ V := mem_connectedComponentIn hp
  have hqW : q ∈ W := mem_connectedComponentIn hq
  have hdis : Disjoint V W := by
    apply disjoint_left.mpr
    intro x hxV hxW
    have he : V = W := (connectedComponentIn_eq hxV).trans (connectedComponentIn_eq hxW).symm
    have hqV : q ∈ V := he.symm ▸ hqW
    exact hqp hqV
  have hpW : p ∉ W := fun h => disjoint_left.mp hdis hpV h
  have hcov : V ∪ W = (range j)ᶜ :=
    (circle_complement_eq_two_components j hj p q hp hq hqp).symm
  have hFV : frontier V = range j := component_frontier_eq_circle j hj p q hp hq hqp
  have hFW : frontier W = range j := component_frontier_eq_circle j hj q p hq hp hpW
  have hclV : closure V = V ∪ range j := by rw [closure_eq_self_union_frontier,hFV]
  have hclW : closure W = W ∪ range j := by rw [closure_eq_self_union_frontier,hFW]
  have hVWc : closure V = Wᶜ := by
    rw [hclV]
    ext x
    have he := Set.ext_iff.mp hcov x
    have hd : ¬ (x ∈ V ∧ x ∈ W) := fun h => disjoint_left.mp hdis h.1 h.2
    simp only [mem_union,mem_compl_iff] at he ⊢
    tauto
  have hWVc : closure W = Vᶜ := by
    rw [hclW]
    ext x
    have he := Set.ext_iff.mp hcov x
    have hd : ¬ (x ∈ V ∧ x ∈ W) := fun h => disjoint_left.mp hdis h.1 h.2
    simp only [mem_union,mem_compl_iff] at he ⊢
    tauto
  have hint : closure V ∩ closure W = range j := by
    rw [hVWc,hWVc,← compl_union,union_comm,hcov,compl_compl]
  have hun : closure V ∪ closure W = univ := by
    rw [hVWc,hWVc,← compl_inter,inter_comm,disjoint_iff_inter_eq_empty.mp hdis,compl_empty]
  exact ⟨hV,hW,hpV,hqW,
    hV.isConnected_iff_isPathConnected.mp (isConnected_connectedComponentIn_iff.mpr hp),
    hW.isConnected_iff_isPathConnected.mp (isConnected_connectedComponentIn_iff.mpr hq),
    hdis,hcov,hFV,hFW,hVWc,hWVc,hint,hun⟩

/-- Every actual boundary point has arbitrarily small circle-frontier regions
with exactly one other side. Both actual closures and the entire outside of
the prescribed neighborhood are controlled, for the SAME protected circle. -/
theorem exists_original_jordan_two_sided_domain (p : BoundarySpace)
    (O : Set BoundarySpace) (hO : O ∈ 𝓝 p) :
    ∃ (U : Set BoundarySpace) (j : C(loopCircle,(U \ {p} : Set BoundarySpace)))
      (V W : Set BoundarySpace) (q : BoundarySpace),
      let J := (singularSubspaceInclusion (U \ {p})).comp j
      IsOpen U ∧ p ∈ U ∧ U ⊆ O ∧ U ≠ univ ∧
      IsClosedEmbedding J ∧ range J ⊆ O \ {p} ∧
      integralSingularHomologyMap 1 j ≠ 0 ∧
      ((ContinuousMap.inclusion (show U \ {p} ⊆ U from sdiff_subset)).comp j).Nullhomotopic ∧
      V = connectedComponentIn (range J)ᶜ p ∧ W = connectedComponentIn (range J)ᶜ q ∧
      IsOpen V ∧ IsOpen W ∧ p ∈ V ∧ q ∈ W ∧
      IsPathConnected V ∧ IsPathConnected W ∧ Disjoint V W ∧ V ∪ W = (range J)ᶜ ∧
      frontier V = range J ∧ frontier W = range J ∧
      IsCompact (closure V) ∧ closure V ⊆ U ∧ Oᶜ ⊆ W ∧
      closure V = Wᶜ ∧ closure W = Vᶜ ∧
      closure V ∩ closure W = range J ∧ closure V ∪ closure W = univ := by
  obtain ⟨U,j,V,hU,hp,hUO,hpr,hJ,hJO,hn,hh,hdef,hV,hpV,hVc,hVk,hVU,hfront,hblock⟩ :=
    exists_original_jordan_full_frontier_domain p O hO
  let J := (singularSubspaceInclusion (U \ {p})).comp j
  have hJU : range J ⊆ U := by rintro _ ⟨t,rfl⟩; exact (j t).property.1
  have hpJ : p ∉ range J := by rintro ⟨t,ht⟩; exact (j t).property.2 ht
  obtain ⟨q,hq⟩ := (ne_univ_iff_exists_notMem U).mp hpr
  have hqJ : q ∉ range J := fun h => hq (hJU h)
  have hqp : q ∉ connectedComponentIn (range J)ᶜ p := by
    rw [← hdef]
    exact fun h => hq (hVU (subset_closure h))
  let W := connectedComponentIn (range J)ᶜ q
  have hs := two_sides J hJ p q hpJ hqJ hqp
  change IsOpen (connectedComponentIn (range J)ᶜ p) ∧ _ at hs
  rw [← hdef] at hs
  obtain ⟨_,hW,_,hqW,_,hWc,hdis,hcov,hFV,hFW,hclV,hclW,hint,hun⟩ := hs
  have hout : Oᶜ ⊆ W := by
    intro x hx
    have hxJ : x ∉ range J := fun h => hx (hUO (hJU h))
    rcases hcov.symm.subset hxJ with hxV | hxW
    · exact (hx (hUO (hVU (subset_closure hxV)))).elim
    · exact hxW
  exact ⟨U,j,V,W,q,hU,hp,hUO,hpr,hJ,hJO,hn,hh,hdef,rfl,
    hV,hW,hpV,hqW,hVc,hWc,hdis,hcov,hFV,hFW,hVk,hVU,hout,hclV,hclW,hint,hun⟩

end RauzyN4.R148BoundaryJordanTwoSides
