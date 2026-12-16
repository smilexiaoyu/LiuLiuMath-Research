import RauzyN4.R148HomologicalPathIntersection
import RauzyN4.R148ActualBoundaryLocalHomologyProfile
import DifferentialGeometry.Topology.Homology.IntegralCoefficientLinearBridge

/-! Closed obstacles meeting in one actual boundary point obey a homological
Phragmen--Brouwer implication. The actual puncture H1 is zero; its fundamental
group is neither computed nor assumed trivial. -/
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology
namespace RauzyN4.R148BoundarySingletonGluing
open R148HomologicalPathIntersection R148ActualPunctureH1 R148BoundaryAbsoluteHomology
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- Avoiding each of two compact obstacles separately implies simultaneous
avoidance when their entire overlap is the specified singleton. -/
theorem joinedIn_compl_union (C D : Set BoundarySpace) (hC : IsClosed C)
    (hD : IsClosed D) (p : BoundarySpace) (hpC : p ∈ C) (hpD : p ∈ D)
    (hCD : C ∩ D ⊆ {p}) {a b : BoundarySpace}
    (hu : JoinedIn Cᶜ a b) (hv : JoinedIn Dᶜ a b) : JoinedIn (C ∪ D)ᶜ a b := by
  letI := boundarySpace_locallyPathConnectedSpace
  let A : Set BoundarySpace := {p}ᶜ
  letI : LocallyPathConnectedSpace A := isOpen_compl_singleton.isOpenEmbedding_subtypeVal.locallyPathConnectedSpace
  let U : Set A := Subtype.val ⁻¹' Cᶜ
  let V : Set A := Subtype.val ⁻¹' Dᶜ
  have hU : IsOpen U := hC.isOpen_compl.preimage continuous_subtype_val
  have hV : IsOpen V := hD.isOpen_compl.preimage continuous_subtype_val
  have ha : a ∈ A := fun he => hu.source_mem (he ▸ hpC)
  have hb : b ∈ A := fun he => hu.target_mem (he ▸ hpC)
  let a' : A := ⟨a,ha⟩
  let b' : A := ⟨b,hb⟩
  have lift {F : Set BoundarySpace} (hpF : p ∈ F) (h : JoinedIn Fᶜ a b) :
      JoinedIn (Subtype.val ⁻¹' Fᶜ : Set A) a' b' := by
    let γ := h.somePath
    have hc (t : unitInterval) : γ t ∈ A := fun he => h.somePath_mem t (he ▸ hpF)
    refine ⟨{ toFun := fun t => ⟨γ t,hc t⟩
              continuous_toFun := γ.continuous.subtype_mk _
              source' := Subtype.ext γ.source
              target' := Subtype.ext γ.target },?_⟩
    intro t
    exact h.somePath_mem t
  have cover (x : A) : x ∈ U ∨ x ∈ V := by
    by_cases hxc : x.val ∈ C
    · exact Or.inr (fun hxd => x.property (hCD ⟨hxc,hxd⟩))
    · exact Or.inl hxc
  have hH : Subsingleton (integralSingularHomology 1 A) :=
    ModuleCat.subsingleton_of_isZero ((actualPunctureH1_isZero p).of_iso (integerCoefficientIso 1 A))
  have hj := joinedIn_inter_of_H1_zero U V hU hV cover hH
    hu.source_mem hu.target_mem hv.source_mem hv.target_mem (lift hpC hu) (lift hpD hv)
  have he : Subtype.val '' (U ∩ V : Set A) ⊆ (C ∪ D)ᶜ := by
    rintro _ ⟨x,hx,rfl⟩ (h|h)
    · exact hx.1 h
    · exact hx.2 h
  exact (hj.map continuous_subtype_val).mono he

end RauzyN4.R148BoundarySingletonGluing
