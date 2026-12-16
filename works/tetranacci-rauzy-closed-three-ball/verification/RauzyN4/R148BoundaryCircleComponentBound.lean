import RauzyN4.R148CyclicH1ComponentBound
import RauzyN4.R148BoundaryTwoPuncture
import RauzyN4.R148CircleTwoArcCover
import RauzyN4.R148BoundaryArcNonseparation

/-! An actual embedded circle has at most two complementary path components
in the actual original boundary. The full two-arc intersection is retained;
its complement cover lives in the actual two-point puncture. -/
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology
namespace RauzyN4.R148BoundaryCircleComponentBound
open R148CyclicH1ComponentBound R148BoundaryTwoPuncture R148CircleTwoArcCover
open R148BoundaryArcNonseparation
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

/-- Any three actual points outside the SAME embedded circle have two joined
in its actual complement. No region count is supplied as a hypothesis. -/
theorem circle_complement_three_points (j : C(loopCircle,BoundarySpace))
    (hj : IsClosedEmbedding j) (p q r : BoundarySpace)
    (hp : p ∉ range j) (hq : q ∉ range j) (hr : r ∉ range j) :
    JoinedIn (range j)ᶜ p q ∨ JoinedIn (range j)ᶜ p r ∨ JoinedIn (range j)ᶜ q r := by
  letI := boundarySpace_locallyPathConnectedSpace
  obtain ⟨A,D,a,b,hab,hA,hD,hcover,hmeet,hAp,hDp⟩ :=
    exists_two_proper_compact_arcs j hj.injective
  have hAC : A ⊆ range j := subset_union_left.trans hcover.subset
  have hDC : D ⊆ range j := subset_union_right.trans hcover.subset
  have hendsA : ({a,b} : Set BoundarySpace) ⊆ A := hmeet.symm.subset.trans inter_subset_left
  have hendsD : ({a,b} : Set BoundarySpace) ⊆ D := hmeet.symm.subset.trans inter_subset_right
  let X := twoPuncture a b
  letI : LocallyPathConnectedSpace X :=
    ((Set.finite_singleton b).insert a).isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.locallyPathConnectedSpace
  let U : Set X := Subtype.val ⁻¹' Aᶜ
  let V : Set X := Subtype.val ⁻¹' Dᶜ
  have hU : IsOpen U := hA.isClosed.isOpen_compl.preimage continuous_subtype_val
  have hV : IsOpen V := hD.isClosed.isOpen_compl.preimage continuous_subtype_val
  have hUV (x : X) : x ∈ U ∨ x ∈ V := by
    by_cases hxA : x.val ∈ A
    · exact Or.inr (fun hxD => x.property (hmeet.subset ⟨hxA,hxD⟩))
    · exact Or.inl hxA
  have hcA : IsPathConnected Aᶜ :=
    ⟨p,fun hx => hp (hAC hx),fun y hy =>
      proper_compact_circle_subset_avoiding_paths j hj A hA hAC hAp
        p y (fun hx => hp (hAC hx)) hy⟩
  have hcD : IsPathConnected Dᶜ :=
    ⟨p,fun hx => hp (hDC hx),fun y hy =>
      proper_compact_circle_subset_avoiding_paths j hj D hD hDC hDp
        p y (fun hx => hp (hDC hx)) hy⟩
  have hUc : IsPathConnected U := hcA.preimage_coe (compl_subset_compl.mpr hendsA)
  have hVc : IsPathConnected V := hcD.preimage_coe (compl_subset_compl.mpr hendsD)
  let lift (x : BoundarySpace) (hx : x ∉ range j) : (U ∩ V : Set X) :=
    ⟨⟨x,fun he => hx (hAC (hendsA he))⟩,
      fun hxA => hx (hAC hxA),fun hxD => hx (hDC hxD)⟩
  have lower {x y : (U ∩ V : Set X)} (h : Joined x y) :
      JoinedIn (range j)ᶜ x.val.val y.val.val := by
    obtain ⟨γ⟩ := h
    refine ⟨γ.map (continuous_subtype_val.comp continuous_subtype_val),?_⟩
    intro t ht
    rcases hcover.symm.subset ht with htA | htD
    · exact (γ t).property.1 htA
    · exact (γ t).property.2 htD
  let E := twoPunctureH1Equiv a b hab
  rcases intersection_three_points U V hU hV hUV hUc hVc E.toLinearMap E.surjective
    (lift p hp) (lift q hq) (lift r hr) with hpq | hpr | hqr
  · exact Or.inl (lower hpq)
  · exact Or.inr (Or.inl (lower hpr))
  · exact Or.inr (Or.inr (lower hqr))

/-- Actual path membership implies membership in the same actual component. -/
theorem JoinedIn.target_component {F : Set BoundarySpace} {p q : BoundarySpace}
    (h : JoinedIn F p q) : q ∈ connectedComponentIn F p :=
  (isPreconnected_range h.somePath.continuous).subset_connectedComponentIn
    ⟨0,h.somePath.source⟩ (range_subset_iff.mpr h.somePath_mem) ⟨1,h.somePath.target⟩

/-- Two distinct original complementary components exhaust the complement. -/
theorem circle_complement_eq_two_components (j : C(loopCircle,BoundarySpace))
    (hj : IsClosedEmbedding j) (p q : BoundarySpace)
    (hp : p ∉ range j) (hq : q ∉ range j)
    (hqp : q ∉ connectedComponentIn (range j)ᶜ p) :
    (range j)ᶜ = connectedComponentIn (range j)ᶜ p ∪ connectedComponentIn (range j)ᶜ q := by
  apply Subset.antisymm
  · intro r hr
    rcases circle_complement_three_points j hj p q r hp hq hr with hpq | hpr | hqr
    · exact (hqp (JoinedIn.target_component hpq)).elim
    · exact Or.inl (JoinedIn.target_component hpr)
    · exact Or.inr (JoinedIn.target_component hqr)
  · exact union_subset (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _)

end RauzyN4.R148BoundaryCircleComponentBound
