import RauzyN4.R148ClosedSplitGeometry

/-! Retain the two specific original parent-circle arcs when constructing a
BinarySplit. This strengthens the EXISTING AY/BA data transport, not the
crosscut partition theorem. No topological disk is an input or output. -/
noncomputable section
open Set Topology
open DifferentialGeometry.Topology
namespace RauzyN4.R148MarkedBinarySplit
open R148FiniteJordanProtection R148ProtectedJordanSubdivision
open R148PointSeparatingSubdivision R148CrosscutCirclePair R148PrescribedCrosscutPartition
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem split_with_marked_arcs (P : Cell) (a b : BoundarySpace)
    (ha : a ∈ range P.circle) (hb : b ∈ range P.circle) (hab : a ≠ b)
    (η : Path a b) (hη : IsClosedEmbedding η) (him : range η ⊆ P.closed)
    (hmeet : range η ∩ range P.circle = {a,b}) :
    ∃ (S : BinarySplit P) (α : Path a b) (β : Path b a),
      range S.cut = range η ∧ IsClosedEmbedding α ∧ IsClosedEmbedding β ∧
      range α ∪ range β = range P.circle ∧ range α ∩ range β = {a,b} ∧
      range S.left.circle = range η ∪ range β ∧
      range S.right.circle = range α ∪ range η := by
  obtain ⟨α,β,J₀,J₁,hα,hβ,hcov,hmeetA,hJ₀,hJ₁,hr₀,hr₁,hun,hin⟩ :=
    crosscut_circle_pair P.circle P.embedded a b ha hb hab η hη hmeet
  obtain ⟨q,hq⟩ := P.outside_pathConnected.nonempty
  obtain ⟨V₀,V₁,hV₀,hV₁,hVc₀,hVc₁,hd,h0P,h1P,hpart,hF₀,hF₁,hclun,hclin⟩ :=
    crosscut_partitions_prescribed P.circle P.embedded P.inside P.outside
      P.inside_pathConnected P.outside_pathConnected P.sides_cover P.inside_frontier
      P.outside_frontier P.inside_closure P.outside_closure q hq a b ha hb hab η hη him hmeet
      α β J₀ J₁ hα hβ hcov hmeetA hJ₀ hJ₁ hr₀ hr₁ hun hin
  have hqP : q ∉ P.closed := by rw [Cell.closed,P.inside_closure]; exact not_not.mpr hq
  obtain ⟨L,hLV,hLJ⟩ := cell_of_open_side J₀ hJ₀ V₀ hV₀ hVc₀ hF₀ q
    (fun h => hqP (closure_mono h0P h))
  obtain ⟨R,hRV,hRJ⟩ := cell_of_open_side J₁ hJ₁ V₁ hV₁ hVc₁ hF₁ q
    (fun h => hqP (closure_mono h1P h))
  have hLc : L.closed = closure V₀ := congrArg closure hLV
  have hRc : R.closed = closure V₁ := congrArg closure hRV
  have hint (t : unitInterval) (h0 : t ≠ 0) (h1 : t ≠ 1) : η t ∈ P.inside := by
    have hc := him (mem_range_self t)
    rw [Cell.closed,closure_eq_self_union_frontier,P.inside_frontier] at hc
    rcases hc with hi|hc
    · exact hi
    · rcases hmeet.subset ⟨mem_range_self t,hc⟩ with he|he
      · exact False.elim (h0 (hη.injective (he.trans η.source.symm)))
      · exact False.elim (h1 (hη.injective (he.trans η.target.symm)))
  let S : BinarySplit P := {
    left := L, right := R, a := a, b := b, distinct := hab, cut := η, embedded := hη
    carrier_in := him, interior_in := hint, parent_meet := hmeet
    child_disjoint := by rwa [hLV,hRV]
    left_in := hLV ▸ h0P
    right_in := hRV ▸ h1P
    residual := by rwa [hLV,hRV]
    closure_union := by rwa [hLc,hRc]
    closure_meet := by rwa [hLc,hRc]
    circle_union := by rwa [hLJ,hRJ]
    circle_meet := by rwa [hLJ,hRJ] }
  exact ⟨S,α,β,rfl,hα,hβ,hcov,hmeetA,hLJ ▸ hr₀,hRJ ▸ hr₁⟩

end RauzyN4.R148MarkedBinarySplit
