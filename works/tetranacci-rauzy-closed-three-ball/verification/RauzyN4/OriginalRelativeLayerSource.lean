import RauzyN4.RelativeInnerTermination
import RauzyN4.FrozenClosedCarrierRelativeGoal

/-! The protected source is the EARLIER ORIGINAL END SURFACE, not a
new abstract marker. Its injectivity is obtained from the paid original
interlayer map. The ambient for the trace is the closed original layer. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalRelativeLayerSource
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalCompactLayer OriginalLayerPolyhedron
open OriginalLayerMaps OriginalLayerManifold
open MixedCoreGoal RelativeInnerCoreGoal RelativeBoundaryProtection
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
local instance : DecidableEq R3Coordinates:=Classical.decEq _
variable {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}

abbrev rootCoordinates (C:EndSurfaceCore O hO p)(i:Index O):Set R3Coordinates:=
  (connectedComponentComplex (boundaryComplex 3 C.complex) (surfaceIndex C i)).space

theorem exists_original_protected_source (C D:EndSurfaceCore O hO p)(hp:p∉O)
    (hCD:C.carrier⊆interior D.carrier)(i:Index O) :
    ∃N:MultiCoreIn (coordinateCarrier C D i),IsConnected N.carrier ∧
      N.carrier=coordinateCarrier C D i ∧ coordinateChart p '' N.carrier=carrier C D i ∧
      Protected (rootCoordinates C i) N := by
  obtain ⟨R,hRf,hR,hRc,hRsp,him,_⟩:=exists_original_PL_layer C D hp hCD i
  letI:Finite R.faces:=hRf.to_subtype
  let LC:=connectedComponentComplex (boundaryComplex 3 C.complex) (surfaceIndex C i)
  let LD:=connectedComponentComplex (boundaryComplex 3 D.complex) (surfaceIndex D i)
  letI:Finite LC.faces:=(connectedComponentComplex_faces_finite _ _).to_subtype
  letI:Finite LD.faces:=(connectedComponentComplex_faces_finite _ _).to_subtype
  have hf:=coordinateChart_open p
  have hbd:(boundaryComplex 3 R).space=LC.space∪LD.space:=by
    rw [←frontier_space_eq_boundaryComplex_space_of_finrank (by simp [R3Coordinates]) R hR,
      hRsp,coordinate_frontier C D hCD i]
  have hd:Disjoint LC.space LD.space:=
    (Set.disjoint_image_iff hf.injective).mp (OriginalCompactLayer.surfaces_disjoint C D hCD i)
  obtain ⟨j,hj⟩:=component_of_closed_partition (boundaryComplex 3 R)
    (isConnected_connectedComponentComplex_space _ _) (isPolyhedron_space LC).isClosed
    (isPolyhedron_space LD).isClosed hd hbd
  let N:MultiCoreIn (coordinateCarrier C D i):=⟨R,hRf,hR,hRsp.subset⟩
  have hLR:LC.space⊆R.space:=
    (subset_union_left.trans hbd.symm.subset).trans (boundaryComplex_space_subset 3 R)
  let e:LC.space≃ₜsurface C i:=hf.isEmbedding.homeomorphImage LC.space
  let es:C(LC.space,surface C i):=⟨e,e.continuous⟩
  let t:C(R.space,carrier C D i):=⟨fun x=>⟨coordinateChart p x.val,him.subset ⟨x.val,x.property,rfl⟩⟩,
    (hf.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let a:C(LC.space,R.space):=ContinuousMap.inclusion hLR
  let j0:=earlierInclusion C D hCD i
  have hroot:∀b:LC.space,Function.Injective (FundamentalGroup.map a b):=by
    intro b u v huv
    have hs:Function.Injective (FundamentalGroup.map es b):=
      (bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse
        e.symm.toHomotopyEquiv es (fun x=>e.symm_apply_apply x) b).1
    apply hs
    apply earlier_inclusion_pi1_injective C D hp hCD i (es b)
    have ht (g:FundamentalGroup LC.space b) :
        FundamentalGroup.map j0 (es b) (FundamentalGroup.map es b g)=
          FundamentalGroup.map t (a b) (FundamentalGroup.map a b g):=by
      induction g using Path.Homotopic.Quotient.ind with
      | mk q=>rfl
    rw [ht u,ht v,huv]
  refine ⟨N,hRc,hRsp,him,j,hj,?_⟩
  exact inclusion_injective_same_source hj.symm hLR
    ((ActualCoreComponents.component_subset (boundaryComplex 3 R) j).trans (boundaryComplex_space_subset 3 R)) hroot

theorem closed_carrier_frozen_goal :
    ClosedCarrierRelativeGoal.FrozenClosedCarrierRelativeInnerCore (E:=R3Coordinates) := by
  intro U hdim S C hS
  obtain ⟨n,T,ht,hTC,hST,hI,V,hV,hSV,hg⟩:=
    RelativeInnerTermination.exists_relative_terminal hdim S C hS
  exact ⟨n,T,ht,hTC,hST,hI,
    MixedCoreSaturationCertified.actual_trace_length_add_final_le_initial hdim ht,V,hV,hSV,hg⟩

end RauzyN4.OriginalRelativeLayerSource
