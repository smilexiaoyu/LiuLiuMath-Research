import RauzyN4.R148BoundaryCircleSeparation

/-! A new circle lying in the closure of an already separated original side
has its inner component inside that same side. This supplies actual child
components without guessing which geometric side is intended. -/
noncomputable section
open Set Topology
open DifferentialGeometry.Topology
namespace RauzyN4.R148NestedCircleSides
open R148BoundaryCircleSeparation R148BoundaryJordanTwoSides
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- The specified old outside remains on the specified new outside. -/
theorem nested_sides (j : C(loopCircle,BoundarySpace)) (hj : IsClosedEmbedding j)
    (V W : Set BoundarySpace) (hWc : IsPathConnected W)
    (hclV : closure V = Wᶜ) (hclW : closure W = Vᶜ)
    (hJV : range j ⊆ closure V) (q : BoundarySpace) (hqW : q ∈ W) :
    ∃ (I O : Set BoundarySpace) (r : BoundarySpace),
      I = connectedComponentIn (range j)ᶜ r ∧ O = connectedComponentIn (range j)ᶜ q ∧
      IsOpen I ∧ IsOpen O ∧ r ∈ I ∧ q ∈ O ∧
      IsPathConnected I ∧ IsPathConnected O ∧ Disjoint I O ∧
      I ∪ O = (range j)ᶜ ∧ frontier I = range j ∧ frontier O = range j ∧
      closure I = Oᶜ ∧ closure O = Iᶜ ∧
      I ⊆ V ∧ W ⊆ O ∧ closure W ∩ (range j)ᶜ ⊆ O := by
  have hWsafe : W ⊆ (range j)ᶜ := by
    intro x hx hxJ
    have hn := hJV hxJ
    rw [hclV] at hn
    exact hn hx
  obtain ⟨r,hr,hrq⟩ := circle_has_other_component j hj q (hWsafe hqW)
  let O := connectedComponentIn (range j)ᶜ q
  let I := connectedComponentIn (range j)ᶜ r
  obtain ⟨hO,hI,hq,hrI,hOc,hIc,hdis,hcov,hFO,hFI,hclO,hclI,_,_⟩ :=
    two_sides j hj q r (hWsafe hqW) hr hrq
  have hWO : W ⊆ O :=
    hWc.isConnected.isPreconnected.subset_connectedComponentIn hqW hWsafe
  have hWclos : closure W ∩ (range j)ᶜ ⊆ O := by
    rintro x ⟨hx,hxc⟩
    change x ∈ connectedComponentIn (range j)ᶜ q
    rw [← closure_connectedComponentIn_inter (range j)ᶜ q]
    exact ⟨closure_mono hWO hx,hxc⟩
  have hIV : I ⊆ V := by
    intro x hx
    by_contra hxV
    have hxW : x ∈ closure W := hclW.symm ▸ hxV
    have hxO := hWclos ⟨hxW,connectedComponentIn_subset _ _ hx⟩
    exact disjoint_left.mp hdis hxO hx
  exact ⟨I,O,r,rfl,rfl,hI,hO,hrI,hq,hIc,hOc,hdis.symm,
    (union_comm I O).trans hcov,hFI,hFO,hclI,hclO,hIV,hWO,hWclos⟩

end RauzyN4.R148NestedCircleSides
