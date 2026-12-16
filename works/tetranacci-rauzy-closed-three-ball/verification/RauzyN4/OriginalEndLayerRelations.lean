import RauzyN4.FrozenOriginalEndPi1Goal

/-! Exact finite relation detection in the ORIGINAL compact interlayers.
The compact homotopy images themselves are captured. No infinite family of
relations is silently replaced by one finite batch, and no pi1 injection is assumed. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology
namespace RauzyN4.OriginalEndLayerRelations
open SphericalCoreDomains OriginalPLSurfaceCore OriginalComplementComponents
open OriginalSurfaceCoreExhaustion OriginalIncompressibleEndSurfaces
open OriginalCompactLayer OriginalLayerMaps OriginalLayerExhaustion
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
variable (O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O)

theorem finite_relations_in_one_later_layer (m n:ℕ){i:Index O}{J:Type*}[Finite J]
    (b:layer O hO p hp m n i)
    (u v:J→Path b b)
    (h:∀r,((u r).map (layerToBranch (core O hO p hp m) (core O hO p hp n) i).continuous).Homotopic
      ((v r).map (layerToBranch (core O hO p hp m) (core O hO p hp n) i).continuous)) :
    ∃k:ℕ,∃hnk:n≤k,∀r,
      ((u r).map (laterLayerInclusion O hO p hp m hnk i).continuous).Homotopic
        ((v r).map (laterLayerInclusion O hO p hp m hnk i).continuous) := by
  let H(r:J):=Classical.choice (h r)
  let S(r:J):Set SphereThree:=range (fun z:I×I=>(H r z).val)
  have hS(r:J):IsCompact (S r):=isCompact_range (continuous_subtype_val.comp (H r).continuous)
  have hSB:(⋃r,S r)⊆closedEndBranch (core O hO p hp m) i:=by
    rintro x hx
    obtain ⟨r,z,rfl⟩:=mem_iUnion.mp hx
    exact (H r z).property
  obtain ⟨k0,_,hk0⟩:=compact_capture O hO p hp m i (⋃r,S r) (isCompact_iUnion hS) hSB
  let k:=max n k0
  have hnk:n≤k:=le_max_left _ _
  have hf(r:J)(z:I×I):(H r z).val∈layer O hO p hp m k i:=
    layer_mono_later O hO p hp m (le_max_right n k0) i (hk0 (mem_iUnion.mpr ⟨r,z,rfl⟩))
  refine ⟨k,hnk,?_⟩
  intro r
  exact ⟨{
    toFun:=fun z=>⟨(H r z).val,hf r z⟩
    continuous_toFun:=(continuous_subtype_val.comp (H r).continuous).subtype_mk _
    map_zero_left:=fun t=>Subtype.ext (congrArg (fun w:closedEndBranch (core O hO p hp m) i=>w.val) ((H r).map_zero_left t))
    map_one_left:=fun t=>Subtype.ext (congrArg (fun w:closedEndBranch (core O hO p hp m) i=>w.val) ((H r).map_one_left t))
    prop':=fun t s hs=>Subtype.ext (congrArg (fun w:closedEndBranch (core O hO p hp m) i=>w.val) ((H r).eq_fst t hs)) }⟩

theorem original_relation_iff_eventually (m n:ℕ)(i:Index O)
    (b:layer O hO p hp m n i)(u v:Path b b) :
    (u.map (layerToBranch (core O hO p hp m) (core O hO p hp n) i).continuous).Homotopic
      (v.map (layerToBranch (core O hO p hp m) (core O hO p hp n) i).continuous) ↔
      ∃k:ℕ,∃hnk:n≤k,
        (u.map (laterLayerInclusion O hO p hp m hnk i).continuous).Homotopic
          (v.map (laterLayerInclusion O hO p hp m hnk i).continuous) := by
  constructor
  · intro h
    obtain ⟨k,hnk,hh⟩:=finite_relations_in_one_later_layer O hO p hp m n b
      (fun _:Unit=>u) (fun _:Unit=>v) (fun _=>h)
    exact ⟨k,hnk,hh ()⟩
  · rintro ⟨k,hnk,h⟩
    exact h.map (layerToBranch (core O hO p hp m) (core O hO p hp k) i)

end RauzyN4.OriginalEndLayerRelations
