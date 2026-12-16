import RauzyN4.R148CrosscutMayerVietoris
import RauzyN4.R148BoundaryCircleComponentBound

/-! The same actual crosscut cannot leave three distinct residual components
inside one connected original side. Only four actual paths in the two cover
members are needed; the complementary outside side is not discarded. -/
noncomputable section
open Set Topology
open DifferentialGeometry.Topology
namespace RauzyN4.R148CrosscutComponentBound
open R148CrosscutMayerVietoris R148BoundaryArcNonseparation R148BoundaryTwoPuncture
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000

theorem crosscut_three_points (C S : Set BoundarySpace) (hC : IsClosed C)
    (hS : IsPathConnected S) (hSC : S ⊆ Cᶜ)
    (a b : BoundarySpace) (hab : a ≠ b) (η : Path a b) (hη : IsClosedEmbedding η)
    (hmeet : range η ∩ C = {a,b})
    (p q r : BoundarySpace) (hp : p ∈ S \ range η)
    (hq : q ∈ S \ range η) (hr : r ∈ S \ range η) :
    JoinedIn (C ∪ range η)ᶜ p q ∨ JoinedIn (C ∪ range η)ᶜ p r ∨
      JoinedIn (C ∪ range η)ᶜ q r := by
  letI := boundarySpace_locallyPathConnectedSpace
  let E := range η
  let X := twoPuncture a b
  letI : LocallyPathConnectedSpace X :=
    ((Set.finite_singleton b).insert a).isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.locallyPathConnectedSpace
  let U : Set X := Subtype.val ⁻¹' Eᶜ
  let T : Set X := Subtype.val ⁻¹' Cᶜ
  have hE : IsClosed E := (isCompact_range η.continuous).isClosed
  have hU : IsOpen U := hE.isOpen_compl.preimage continuous_subtype_val
  have hT : IsOpen T := hC.isOpen_compl.preimage continuous_subtype_val
  have hendsE : ({a,b} : Set BoundarySpace) ⊆ E := hmeet.symm.subset.trans inter_subset_left
  have hendsC : ({a,b} : Set BoundarySpace) ⊆ C := hmeet.symm.subset.trans inter_subset_right
  have cover (x : X) : x ∈ U ∨ x ∈ T := by
    by_cases hx : x.val ∈ E
    · exact Or.inr (fun hc => x.property (hmeet.subset ⟨hx,hc⟩))
    · exact Or.inl hx
  let pt (x : BoundarySpace) (hx : x ∈ S \ E) : (U ∩ T : Set X) :=
    ⟨⟨x,fun he => hx.2 (hendsE he)⟩,hx.2,hSC hx.1⟩
  have lift_path {x y : (U ∩ T : Set X)} (F : Set BoundarySpace)
      (hFX : F ⊆ X) (h : JoinedIn F x.val.val y.val.val) :
      JoinedIn (Subtype.val ⁻¹' F : Set X) x.val y.val := by
    obtain ⟨γ,hγ⟩ := h
    refine ⟨{ toFun t := ⟨γ t,hFX (hγ t)⟩
              continuous_toFun := γ.continuous.subtype_mk _
              source' := Subtype.ext γ.source
              target' := Subtype.ext γ.target },?_⟩
    intro t
    exact hγ t
  have ujoin {x y : (U ∩ T : Set X)} : JoinedIn U x.val y.val :=
    lift_path Eᶜ (compl_subset_compl.mpr hendsE)
      (embedded_arc_avoiding_paths η hη x.val.val y.val.val x.property.1 y.property.1)
  have tjoin (x y : BoundarySpace) (hx : x ∈ S \ E) (hy : y ∈ S \ E) :
      JoinedIn T (pt x hx).val (pt y hy).val :=
    lift_path Cᶜ (compl_subset_compl.mpr hendsC)
      ((hS.joinedIn x hx.1 y hy.1).mono hSC)
  have lower {x y : (U ∩ T : Set X)} (h : Joined x y) :
      JoinedIn (C ∪ E)ᶜ x.val.val y.val.val := by
    obtain ⟨γ⟩ := h
    refine ⟨γ.map (continuous_subtype_val.comp continuous_subtype_val),?_⟩
    intro t ht
    exact ht.elim (γ t).property.2 (γ t).property.1
  let H := twoPunctureH1Equiv a b hab
  rcases intersection_three_points_of_joined U T hU hT cover H.toLinearMap H.surjective
    (pt p hp) (pt q hq) (pt r hr) ujoin ujoin (tjoin p q hp hq) (tjoin p r hp hr) with h | h | h
  · exact Or.inl (lower h)
  · exact Or.inr (Or.inl (lower h))
  · exact Or.inr (Or.inr (lower h))

end RauzyN4.R148CrosscutComponentBound
