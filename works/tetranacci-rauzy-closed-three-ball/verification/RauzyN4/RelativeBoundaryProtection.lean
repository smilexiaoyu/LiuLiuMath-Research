import RauzyN4.FrozenRelativeInnerCoreGoal

/-! Local carrier equality preserves the SAME boundary component. Shrinking
retains the pi1-injectivity of a fixed surface by literal inclusion maps. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.RelativeBoundaryProtection
open MixedCoreGoal RelativeInnerCoreGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem component_of_closed_partition
    (K:Geometry.SimplicialComplex ℝ E) {S R:Set E}
    (hS:IsConnected S)(hSc:IsClosed S)(hRc:IsClosed R)(hd:Disjoint S R)
    (hc:K.space=S∪R) :
    ∃j:ConnectedComponents K.space,(connectedComponentComplex K j).space=S := by
  obtain ⟨j,hj⟩:=InteriorCutComponents.exists_component_containing_connected_subset K hS
    (subset_union_left.trans hc.symm.subset)
  have hsub:(connectedComponentComplex K j).space⊆S∪R:=
    (ActualCoreComponents.component_subset K j).trans hc.subset
  rcases subset_or_subset_of_isPreconnected_of_isClosed
    (isConnected_connectedComponentComplex_space K j).isPreconnected hSc hRc hd hsub with h|h
  · exact ⟨j,Subset.antisymm h hj⟩
  · obtain ⟨x,hx⟩:=hS.nonempty
    exact (disjoint_left.mp hd hx (h (hj hx))).elim

theorem boundary_component_retained {U:Set E}(C T:MultiCoreIn U)
    (hdim:Module.finrank ℝ E=3)(j:ConnectedComponents (boundaryComplex 3 C.complex).space)
    (V:Set E)(hV:IsOpen V)
    (hSV:(connectedComponentComplex (boundaryComplex 3 C.complex) j).space⊆V)
    (hg:T.carrier∩V=C.carrier∩V) :
    ∃k:ConnectedComponents (boundaryComplex 3 T.complex).space,
      (connectedComponentComplex (boundaryComplex 3 T.complex) k).space=
        (connectedComponentComplex (boundaryComplex 3 C.complex) j).space := by
  let F:=boundaryComplex 3 C.complex
  let S: Set E:=(connectedComponentComplex F j).space
  letI:Finite F.faces:=(boundaryComplex_faces_finite 3 C.complex).to_subtype
  letI:Finite (connectedComponentComplex F j).faces:=(connectedComponentComplex_faces_finite F j).to_subtype
  have hfr:frontier T.carrier∩V=frontier C.carrier∩V:=by
    rw [←frontier_inter_open_inter hV,hg,frontier_inter_open_inter hV]
  have hSF:S⊆frontier C.carrier:=by
    rw [frontier_space_eq_boundaryComplex_space_of_finrank hdim C.complex C.manifold]
    exact ActualCoreComponents.component_subset F j
  have hrest:IsClosed (frontier C.carrier∩Sᶜ):=by
    rw [frontier_space_eq_boundaryComplex_space_of_finrank hdim C.complex C.manifold]
    exact ExteriorCompressionGeometry.isClosed_sdiff_connectedComponentComplex F j
  let R:Set E:=frontier T.carrier∩((frontier C.carrier∩Sᶜ)∪Vᶜ)
  have hR:IsClosed R:=isClosed_frontier.inter (hrest.union hV.isClosed_compl)
  have hd:Disjoint S R:=by
    apply disjoint_left.mpr
    rintro x hx ⟨_,hh|hh⟩
    · exact hh.2 hx
    · exact hh (hSV hx)
  have he:frontier T.carrier=S∪R:=by
    ext x
    constructor
    · intro hx
      by_cases hs:x∈S
      · exact Or.inl hs
      · right
        refine ⟨hx,?_⟩
        by_cases hv:x∈V
        · exact Or.inl ⟨(hfr.subset ⟨hx,hv⟩).1,hs⟩
        · exact Or.inr hv
    · rintro (hx|hx)
      · exact (hfr.symm.subset ⟨hSF hx,hSV hx⟩).1
      · exact hx.1
  apply component_of_closed_partition (boundaryComplex 3 T.complex)
    (isConnected_connectedComponentComplex_space F j) (isPolyhedron_space _).isClosed hR hd
  rw [←frontier_space_eq_boundaryComplex_space_of_finrank hdim T.complex T.manifold]
  exact he

theorem inclusion_injective_restrict {A B D:Set E}(hAB:A⊆B)(hBD:B⊆D)
    (h:∀a:A,Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion (hAB.trans hBD)) a)) :
    ∀a:A,Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hAB) a) := by
  intro a g z he
  apply h a
  have triangle (u:FundamentalGroup A a) :
    FundamentalGroup.map (ContinuousMap.inclusion hBD) (Set.inclusion hAB a)
      (FundamentalGroup.map (ContinuousMap.inclusion hAB) a u)=
        FundamentalGroup.map (ContinuousMap.inclusion (hAB.trans hBD)) a u:=by
    induction u using Path.Homotopic.Quotient.ind with
    | mk q=>rfl
  rw [←triangle g,←triangle z,he]

theorem inclusion_injective_same_source {A B D:Set E}(he:A=B)(hAD:A⊆D)(hBD:B⊆D)
    (h:∀a:A,Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hAD) a)) :
    ∀b:B,Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hBD) b) := by
  subst B
  exact h

theorem protected_of_shrinking_germ {U:Set E}(C T:MultiCoreIn U)
    (hdim:Module.finrank ℝ E=3)(S:Set E)(hS:Protected S C)
    (hTC:T.carrier⊆C.carrier)(V:Set E)(hV:IsOpen V)(hSV:S⊆V)
    (hg:T.carrier∩V=C.carrier∩V) : Protected S T := by
  obtain ⟨j,hj,hinj⟩:=hS
  obtain ⟨k,hk⟩:=boundary_component_retained C T hdim j V hV (hj.subset.trans hSV) hg
  refine ⟨k,hk.trans hj,?_⟩
  let hST:(connectedComponentComplex (boundaryComplex 3 T.complex) k).space⊆T.carrier:=
    (ActualCoreComponents.component_subset _ k).trans (boundaryComplex_space_subset 3 T.complex)
  apply inclusion_injective_restrict hST hTC
  exact inclusion_injective_same_source hk.symm
    ((ActualCoreComponents.component_subset _ j).trans (boundaryComplex_space_subset 3 C.complex))
    (hST.trans hTC) hinj

end RauzyN4.RelativeBoundaryProtection
