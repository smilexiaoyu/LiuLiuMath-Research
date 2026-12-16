import RauzyN4.R148ConnectedObstacleHomology
import RauzyN4.R148CrosscutMayerVietoris
import RauzyN4.R148MarkedCircleArcs
import RauzyN4.R148BoundaryJordanTwoSides

/-! Every actual embedded circle with a specified exterior point separates.
The missing lower bound comes from a genuine zero map on each half-arc
complement, not from planar Jordan theory. AW supplies the upper bound. -/
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology DifferentialGeometry.Homology
namespace RauzyN4.R148BoundaryCircleSeparation
open R148ConnectedObstacleHomology R148CrosscutMayerVietoris
open R148BoundaryTwoPuncture R148CircleTwoArcCover R148MarkedCircleArcs
open R148BoundaryArcNonseparation R148BoundaryJordanTwoSides
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

theorem circle_complement_not_pathConnected (j : C(loopCircle,BoundarySpace))
    (hj : IsClosedEmbedding j) (p : BoundarySpace) (hp : p ∉ range j) :
    ¬ IsPathConnected (range j)ᶜ := by
  intro hconn
  obtain ⟨A₀,D₀,a,b,hab,_,_,hcov₀,hmeet₀,_,_⟩ :=
    exists_two_proper_compact_arcs j hj.injective
  have habC : ({a,b} : Set BoundarySpace) ⊆ range j :=
    hmeet₀.symm.subset.trans (inter_subset_left.trans (subset_union_left.trans hcov₀.subset))
  obtain ⟨α,β,hα,hβ,hcov,hmeet⟩ := exists_marked_arcs j hj a b
    (habC (Or.inl rfl)) (habC (Or.inr rfl)) hab
  let A := range α
  let D := range β
  have hA : IsCompact A := isCompact_range α.continuous
  have hD : IsCompact D := isCompact_range β.continuous
  have hAC : A ⊆ range j := subset_union_left.trans hcov.subset
  have hDC : D ⊆ range j := subset_union_right.trans hcov.subset
  have hendsA : ({a,b} : Set BoundarySpace) ⊆ A := hmeet.symm.subset.trans inter_subset_left
  have hendsD : ({a,b} : Set BoundarySpace) ⊆ D := hmeet.symm.subset.trans inter_subset_right
  let X := twoPuncture a b
  let U : Set X := Subtype.val ⁻¹' Aᶜ
  let V : Set X := Subtype.val ⁻¹' Dᶜ
  have hU : IsOpen U := hA.isClosed.isOpen_compl.preimage continuous_subtype_val
  have hV : IsOpen V := hD.isClosed.isOpen_compl.preimage continuous_subtype_val
  have cover (x : X) : x ∈ U ∨ x ∈ V := by
    by_cases hxA : x.val ∈ A
    · exact Or.inr (fun hxD => x.property (hmeet.subset ⟨hxA,hxD⟩))
    · exact Or.inl hxA
  have hAc : IsPathConnected Aᶜ := ⟨p,fun h => hp (hAC h),fun y hy =>
    embedded_arc_avoiding_paths α hα p y (fun h => hp (hAC h)) hy⟩
  have hUc : IsPathConnected U := hAc.preimage_coe (compl_subset_compl.mpr hendsA)
  have hIeq : U ∩ V = (Subtype.val ⁻¹' (range j)ᶜ : Set X) := by
    ext x
    change (x.val ∉ A ∧ x.val ∉ D) ↔ x.val ∉ range j
    rw [← hcov]
    exact not_or.symm
  have hIc : IsPathConnected (U ∩ V) := by
    rw [hIeq]
    exact hconn.preimage_coe (compl_subset_compl.mpr habC)
  have zero_map (K : Set BoundarySpace) (hK : _root_.IsPreconnected K)
      (hends : ({a,b} : Set BoundarySpace) ⊆ K) :
      integralSingularHomologyMap 1
        (singularSubspaceInclusion (Subtype.val ⁻¹' Kᶜ : Set X)) = 0 := by
    let g : C((Subtype.val ⁻¹' Kᶜ : Set X),(Kᶜ : Set BoundarySpace)) := {
      toFun z := ⟨z.val.val,z.property⟩
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
    have hz := connected_obstacle_to_twoPuncture_H1_zero K hK a b
      (hends (Or.inl rfl)) (hends (Or.inr rfl)) hab
    let f : C((Kᶜ : Set BoundarySpace),X) := ContinuousMap.inclusion
      (compl_subset_compl.mpr hends)
    have he : singularSubspaceInclusion (Subtype.val ⁻¹' Kᶜ : Set X) = f.comp g := rfl
    rw [he,integralSingularHomologyMap_comp]
    change (integralSingularHomologyMap 1 f).comp _ = 0
    rw [show integralSingularHomologyMap 1 f = 0 from hz,LinearMap.zero_comp]
  have hu0 := zero_map A (isPreconnected_range α.continuous) hendsA
  have hv0 := zero_map D (isPreconnected_range β.continuous) hendsD
  have hs0 (z : integralSingularHomology 1 U × integralSingularHomology 1 V) :
      singularMayerVietorisSumMap integralSingularCoefficients
        (TopCat.of X) U V 1 z = 0 := by
    change integralSingularHomologyMap 1 (singularSubspaceInclusion U) z.1 +
      integralSingularHomologyMap 1 (singularSubspaceInclusion V) z.2 = 0
    rw [hu0,hv0]
    simp only [LinearMap.zero_apply,add_zero]
  let E := twoPunctureH1Equiv a b hab
  obtain ⟨z,hz⟩ := sum_surjective_of_pathConnected_inter U V hU hV cover hUc hIc (E 1)
  have he0 : E 1 = 0 := hz.symm.trans (hs0 z)
  exact one_ne_zero (E.injective (he0.trans (map_zero E).symm))

/-- The outside point remains fixed; a genuinely distinct component is produced. -/
theorem circle_has_other_component (j : C(loopCircle,BoundarySpace))
    (hj : IsClosedEmbedding j) (p : BoundarySpace) (hp : p ∉ range j) :
    ∃ q : BoundarySpace, q ∉ range j ∧ q ∉ connectedComponentIn (range j)ᶜ p := by
  letI := boundarySpace_locallyPathConnectedSpace
  by_contra hn
  have hfull : connectedComponentIn (range j)ᶜ p = (range j)ᶜ := by
    apply Subset.antisymm (connectedComponentIn_subset _ _)
    intro q hq
    by_contra hqp
    exact hn ⟨q,hq,hqp⟩
  have hc : IsPathConnected (connectedComponentIn (range j)ᶜ p) :=
    (isCompact_range j.continuous).isClosed.isOpen_compl.connectedComponentIn.isConnected_iff_isPathConnected.mp
      (isConnected_connectedComponentIn_iff.mpr hp)
  rw [hfull] at hc
  exact circle_complement_not_pathConnected j hj p hp hc

end RauzyN4.R148BoundaryCircleSeparation
