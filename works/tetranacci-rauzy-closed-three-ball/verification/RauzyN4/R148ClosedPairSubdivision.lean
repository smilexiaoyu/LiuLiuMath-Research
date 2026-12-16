import RauzyN4.R148CircleAlternatingPairs
import RauzyN4.R148MixedPointSeparation

/-! Every pair of distinct points of the ENTIRE original closed Jordan cell
can be separated by an actual BinarySplit into exclusive CLOSED children.
Boundary and old-seam points are included, not silently treated as interior. -/
noncomputable section
open Set Topology Filter
open DifferentialGeometry.Topology
namespace RauzyN4.R148ClosedPairSubdivision
open R148FiniteJordanProtection R148ProtectedJordanSubdivision R148PointSeparatingSubdivision
open R148ClosedSplitGeometry R148MarkedBinarySplit R148CircleAlternatingPairs
open R148MarkedCircleArcs R148CellBridges R148MixedPointSeparation
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

/-- Two distinct specified points ON the original parent circle. -/
theorem boundary_pair_separating_split (P : Cell) (x y : BoundarySpace)
    (hx : x ∈ range P.circle) (hy : y ∈ range P.circle) (hxy : x ≠ y) :
    ∃ S : BinarySplit P, x ∈ S.left.closed ∧ x ∉ S.right.closed ∧
      y ∈ S.right.closed ∧ y ∉ S.left.closed := by
  obtain ⟨α,β,hα,hβ,hcov,hmeet⟩ := exists_marked_arcs P.circle P.embedded x y hx hy hxy
  obtain ⟨N,M,hN,hM,hNM,hCN,hCM,hNβ,hMα⟩ :=
    alternating_endpoint_patches (range P.circle) α β hα hβ hcov hmeet
  obtain ⟨T,haN,hbM,_,_⟩ := protected_split_between_patches P (fun _ : Unit => P) ∅
    (by simp) (by simp) N M hN hM hNM hCN hCM
  have ha : T.a ∈ range P.circle := (T.parent_meet.symm.subset (Or.inl rfl)).2
  have hb : T.b ∈ range P.circle := (T.parent_meet.symm.subset (Or.inr rfl)).2
  have haβ : T.a ∉ range β := hNβ haN
  have hbα : T.b ∉ range α := hMα hbM
  have hxne : x ≠ T.a ∧ x ≠ T.b :=
    ⟨fun he => haβ ⟨1,β.target.trans he⟩,fun he => hbα ⟨0,α.source.trans he⟩⟩
  have hyne : y ≠ T.a ∧ y ≠ T.b :=
    ⟨fun he => haβ ⟨0,β.source.trans he⟩,fun he => hbα ⟨1,α.target.trans he⟩⟩
  have hxcut : x ∉ range T.cut := fun hc =>
    (T.parent_meet.subset ⟨hc,hx⟩).elim hxne.1 hxne.2
  have hycut : y ∉ range T.cut := fun hc =>
    (T.parent_meet.subset ⟨hc,hy⟩).elim hyne.1 hyne.2
  obtain ⟨S,σ,τ,hS,hσ,hτ,hst,hint,hCL,hCR⟩ :=
    split_with_marked_arcs P T.a T.b ha hb T.distinct T.cut T.embedded T.carrier_in T.parent_meet
  have notL (z : BoundarySpace) (hz : z ∈ range P.circle)
      (hzc : z ∉ range T.cut) (hzτ : z ∉ range τ) : z ∉ S.left.closed := by
    intro hc
    have h := closed_meets_parent_circle S.left P S.left_in ⟨hc,hz⟩
    rw [hCL] at h
    exact h.elim hzc hzτ
  have notR (z : BoundarySpace) (hz : z ∈ range P.circle)
      (hzc : z ∉ range T.cut) (hzσ : z ∉ range σ) : z ∉ S.right.closed := by
    intro hc
    have h := closed_meets_parent_circle S.right P S.right_in ⟨hc,hz⟩
    rw [hCR] at h
    exact h.elim hzσ hzc
  have memL (z : BoundarySpace) (hz : z ∈ range τ) : z ∈ S.left.closed :=
    circle_subset_closed S.left (hCL.symm ▸ Or.inr hz)
  have memR (z : BoundarySpace) (hz : z ∈ range σ) : z ∈ S.right.closed :=
    circle_subset_closed S.right (hCR.symm ▸ Or.inl hz)
  rcases alternating_pairs (range P.circle) α β hcov hmeet haβ hbα σ τ hst hint with
    ⟨hxσ,hxτ,hyτ,hyσ⟩ | ⟨hxτ,hxσ,hyσ,hyτ⟩
  · exact ⟨swap S,memR x hxσ,notL x hx hxcut hxτ,memL y hyτ,notR y hy hycut hyσ⟩
  · exact ⟨S,memL x hxτ,notR x hx hxcut hxσ,memR y hyσ,notL y hy hycut hyτ⟩

/-- ALL closed-parent point types, with prescribed left/right order and
exclusion from the other WHOLE closure. No unknown splitting hypothesis. -/
theorem exists_closed_pair_separating_split (P : Cell) (x y : BoundarySpace)
    (hx : x ∈ P.closed) (hy : y ∈ P.closed) (hxy : x ≠ y) :
    ∃ S : BinarySplit P, x ∈ S.left.closed ∧ x ∉ S.right.closed ∧
      y ∈ S.right.closed ∧ y ∉ S.left.closed := by
  by_cases hxi : x ∈ P.inside
  · exact interior_closed_separating_split P x y hxi hy hxy
  by_cases hyi : y ∈ P.inside
  · obtain ⟨S,hyl,hyR,hxr,hxL⟩ := interior_closed_separating_split P y x hyi hx hxy.symm
    exact ⟨swap S,hxr,hxL,hyl,hyR⟩
  · have hxC : x ∈ range P.circle := P.inside_frontier ▸
      (show x ∈ frontier P.inside from ⟨hx,by rwa [P.inside_open.interior_eq]⟩)
    have hyC : y ∈ range P.circle := P.inside_frontier ▸
      (show y ∈ frontier P.inside from ⟨hy,by rwa [P.inside_open.interior_eq]⟩)
    exact boundary_pair_separating_split P x y hxC hyC hxy

/-- Separation is stable on actual neighborhoods of BOTH marked points. -/
theorem exists_closed_pair_neighborhood_split (P : Cell) (x y : BoundarySpace)
    (hx : x ∈ P.closed) (hy : y ∈ P.closed) (hxy : x ≠ y) :
    ∃ (S : BinarySplit P) (N M : Set BoundarySpace),
      IsOpen N ∧ IsOpen M ∧ x ∈ N ∧ y ∈ M ∧
      Disjoint N S.right.closed ∧ Disjoint M S.left.closed ∧
      P.closed ∩ N ⊆ S.left.closed ∧ P.closed ∩ M ⊆ S.right.closed := by
  obtain ⟨S,hxL,hxR,hyR,hyL⟩ := exists_closed_pair_separating_split P x y hx hy hxy
  refine ⟨S,S.right.closedᶜ,S.left.closedᶜ,S.right.closed_isClosed.isOpen_compl,
    S.left.closed_isClosed.isOpen_compl,hxR,hyL,disjoint_compl_left,disjoint_compl_left,?_,?_⟩
  · rintro z ⟨hz,hzR⟩
    exact (S.closure_union.symm.subset hz).resolve_right hzR
  · rintro z ⟨hz,hzL⟩
    exact (S.closure_union.symm.subset hz).resolve_left hzL

end RauzyN4.R148ClosedPairSubdivision
