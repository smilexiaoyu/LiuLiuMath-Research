import RauzyN4.R148ForcedPairCrosscut

/-! The original binary subdivision now forces two specified points into
DIFFERENT open children. The whole closures still cover the parent and
intersect exactly in the actual crosscut. This is not a mesh-decay or disk
parametrization assertion. -/
noncomputable section
open Set Topology Filter
open DifferentialGeometry.Topology
namespace RauzyN4.R148PointSeparatingSubdivision
open R148FiniteJordanProtection R148ProtectedJordanSubdivision
open R148ForcedPairCrosscut R148BoundaryCrosscutPartition
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

def swap {P : Cell} (S : BinarySplit P) : BinarySplit P where
  left := S.right
  right := S.left
  a := S.a
  b := S.b
  distinct := S.distinct
  cut := S.cut
  embedded := S.embedded
  carrier_in := S.carrier_in
  interior_in := S.interior_in
  parent_meet := S.parent_meet
  child_disjoint := S.child_disjoint.symm
  left_in := S.right_in
  right_in := S.left_in
  residual := S.residual.trans (union_comm _ _)
  closure_union := (union_comm _ _).trans S.closure_union
  closure_meet := (inter_comm _ _).trans S.closure_meet
  circle_union := (union_comm _ _).trans S.circle_union
  circle_meet := (inter_comm _ _).trans S.circle_meet

/-- Retain a supplied actual crosscut while rebuilding both complete child
records. All cell fields are proved by AY and AZ, not asserted. -/
theorem binarySplit_of_crosscut (P : Cell) (a b : BoundarySpace)
    (ha : a ∈ range P.circle) (hb : b ∈ range P.circle) (hab : a ≠ b)
    (η : Path a b) (hη : IsClosedEmbedding η) (him : range η ⊆ P.closed)
    (hmeet : range η ∩ range P.circle = {a,b}) :
    ∃ S : BinarySplit P, range S.cut = range η := by
  obtain ⟨q,hq⟩ := P.outside_pathConnected.nonempty
  obtain ⟨J₀,J₁,V₀,V₁,hJ₀,hJ₁,hun,hin,hV₀,hV₁,hVc₀,hVc₁,hd,h0P,h1P,
    hpart,hF₀,hF₁,hclun,hclin⟩ := crosscut_partitions_side
      P.circle P.embedded P.inside P.outside P.inside_pathConnected P.outside_pathConnected
      P.sides_cover P.inside_frontier P.outside_frontier P.inside_closure P.outside_closure
      q hq a b ha hb hab η hη him hmeet
  have hqP : q ∉ P.closed := by rw [Cell.closed,P.inside_closure]; exact not_not.mpr hq
  obtain ⟨L,hLV,hLJ⟩ := cell_of_open_side J₀ hJ₀ V₀ hV₀ hVc₀ hF₀ q
    (fun h => hqP (closure_mono h0P h))
  obtain ⟨R,hRV,hRJ⟩ := cell_of_open_side J₁ hJ₁ V₁ hV₁ hVc₁ hF₁ q
    (fun h => hqP (closure_mono h1P h))
  have hLclosed : L.closed = closure V₀ := congrArg closure hLV
  have hRclosed : R.closed = closure V₁ := congrArg closure hRV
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
    closure_union := by rwa [hLclosed,hRclosed]
    closure_meet := by rwa [hLclosed,hRclosed]
    circle_union := by rwa [hLJ,hRJ]
    circle_meet := by rwa [hLJ,hRJ] }
  exact ⟨S,rfl⟩

/-- Strong progress, with a specified order of the two children. Unlike AZ,
these two specified points cannot be retained in one and the same child. -/
theorem exists_point_separating_split (P : Cell) (x y : BoundarySpace)
    (hx : x ∈ P.inside) (hy : y ∈ P.inside) (hxy : x ≠ y) :
    ∃ S : BinarySplit P, x ∈ S.left.inside ∧ y ∈ S.right.inside := by
  obtain ⟨a,b,η,ha,hb,hab,hη,him,hmeet,hxη,hyη,hnot⟩ :=
    exists_point_separating_crosscut P x y hx hy hxy
  obtain ⟨S,hS⟩ := binarySplit_of_crosscut P a b ha hb hab η hη him hmeet
  have hxcut : x ∉ range S.cut := hS ▸ hxη
  have hycut : y ∉ range S.cut := hS ▸ hyη
  have hnotS : ¬ JoinedIn (P.inside \ range S.cut) x y := by rwa [hS]
  have hleft : ¬ (x ∈ S.left.inside ∧ y ∈ S.left.inside) := by
    rintro ⟨hxl,hyl⟩
    apply hnotS
    exact (S.left.inside_pathConnected.joinedIn x hxl y hyl).mono
      (fun z hz => S.residual.symm.subset (Or.inl hz))
  have hright : ¬ (x ∈ S.right.inside ∧ y ∈ S.right.inside) := by
    rintro ⟨hxr,hyr⟩
    apply hnotS
    exact (S.right.inside_pathConnected.joinedIn x hxr y hyr).mono
      (fun z hz => S.residual.symm.subset (Or.inr hz))
  rcases S.residual.subset ⟨hx,hxcut⟩ with hxl|hxr
  · rcases S.residual.subset ⟨hy,hycut⟩ with hyl|hyr
    · exact False.elim (hleft ⟨hxl,hyl⟩)
    · exact ⟨S,hxl,hyr⟩
  · rcases S.residual.subset ⟨hy,hycut⟩ with hyl|hyr
    · exact ⟨swap S,hxr,hyl⟩
    · exact False.elim (hright ⟨hxr,hyr⟩)

/-- Every original point and neighborhood yields a proved actual parent
with forced pair separation. No unknown cell, separator or chart is an input. -/
theorem exists_original_pair_separating_region (p : BoundarySpace)
    (O : Set BoundarySpace) (hO : O ∈ 𝓝 p) :
    ∃ P : Cell, p ∈ P.inside ∧ P.closed ⊆ O ∧
      ∀ x ∈ P.inside, ∀ y ∈ P.inside, x ≠ y →
        ∃ S : BinarySplit P, x ∈ S.left.inside ∧ y ∈ S.right.inside := by
  obtain ⟨P,hp,hPO⟩ := exists_small_cell p O hO
  exact ⟨P,hp,hPO,fun x hx y hy hxy => exists_point_separating_split P x y hx hy hxy⟩

end RauzyN4.R148PointSeparatingSubdivision
