import RauzyN4.OriginalClosedBranchFG
import RauzyN4.FrozenOriginalEndPi1Goal

/-! The finite-generator carrier is placed inside the LITERAL original
compact PL interlayer. The later index is chosen before all original ends
and all basepoints/loops; no abstract isomorphism replaces the inclusion. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalEndLayerGenerators
open SphericalCoreDomains OriginalFiniteEnds OriginalPLSurfaceCore
open OriginalComplementComponents OriginalSurfaceCoreExhaustion OriginalIncompressibleEndSurfaces
open OriginalCompactLayer OriginalLayerMaps OriginalLayerExhaustion OriginalEndPi1Goal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
local instance : DecidableEq R3Coordinates:=Classical.decEq _
variable (O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O)

theorem layer_pathConnected (m n:ℕ)(hmn:m<n)(i:Index O) :
    IsPathConnected (layer O hO p hp m n i) := by
  obtain ⟨R,hRf,hR,hRc,he,_⟩:=all_original_compact_PL_layers O hO p hp m n hmn i
  letI:Finite R.faces:=hRf.to_subtype
  letI:LocallyPathConnectedSpace R.space:=InteriorHandlePi1.locallyPathConnectedSpace_finite_complex R
  letI:ConnectedSpace R.space:=isConnected_iff_connectedSpace.mp hRc
  letI:PathConnectedSpace R.space:=PathConnectedSpace.of_locallyPathConnectedSpace
  have hpc:IsPathConnected R.space:=isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  have him:=hpc.image (coordinateChart_open p).continuous
  rwa [he] at him

theorem one_end_layer_capture (m:ℕ)(i:Index O) :
    ∃n:ℕ,m<n ∧ LayerCapture (core O hO p hp m) (core O hO p hp n) i := by
  let C:=core O hO p hp m
  let B:=closedEndBranch C i
  obtain ⟨z,hz⟩:=surface_nonempty C i
  let b:B:=surfaceToBranch C i ⟨z,hz⟩
  letI:=OriginalClosedBranchFG.original_closed_branch_fg C hp i b
  obtain ⟨K,hK,_,hbK,hgen⟩:=FiniteLoopCore.exists_compact_generator_carrier b
  have hKB:(Subtype.val:B→SphereThree) '' K⊆B:=by
    rintro x ⟨y,_,rfl⟩;exact y.property
  obtain ⟨n,hmn,hn⟩:=compact_capture O hO p hp m i
    ((Subtype.val:B→SphereThree) '' K) (hK.image continuous_subtype_val) hKB
  let W:=layer O hO p hp m n i
  let V:Set B:=(Subtype.val:B→SphereThree) ⁻¹' W
  have hKV:K⊆V:=fun y hy=>hn ⟨y,hy,rfl⟩
  have hbV:b∈V:=hKV hbK
  let a:V:=⟨b,hbV⟩
  let j:C(V,W):=⟨fun y=>⟨y.val.val,y.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let f:=layerToBranch C (core O hO p hp n) i
  have triangle (g:FundamentalGroup V a) :
      FundamentalGroup.map f (j a) (FundamentalGroup.map j a g)=
        FiniteLoopCore.inclusionPi1 V b hbV g:=by
    induction g using Path.Homotopic.Quotient.ind with
    | mk q=>
      rw [FiniteLoopCore.inclusionPi1,FundamentalGroup.mapOfEq_apply,
        Path.Homotopic.Quotient.cast_rfl_rfl]
      change Path.Homotopic.Quotient.mk ((q.map j.continuous).map f.continuous)=
        Path.Homotopic.Quotient.mk (q.map continuous_subtype_val)
      apply congrArg Path.Homotopic.Quotient.mk
      apply Path.ext
      rfl
  have hs:Function.Surjective (FundamentalGroup.map f (j a)):=by
    intro g
    obtain ⟨u,hu⟩:=(hgen V hKV hbV) g
    exact ⟨FundamentalGroup.map j a u,(triangle u).trans hu⟩
  refine ⟨n,hmn,?_⟩
  intro x
  letI:PathConnectedSpace W:=isPathConnected_iff_pathConnectedSpace.mp (layer_pathConnected O hO p hp m n hmn i)
  exact GeneratorCoreAmbientBridge.surjective_map_at_path_target f
    (PathConnectedSpace.somePath (j a) x) hs

theorem layer_capture_mono (m n k:ℕ)(hmn:m<n)(hnk:n≤k)(i:Index O)
    (h:LayerCapture (core O hO p hp m) (core O hO p hp n) i) :
    LayerCapture (core O hO p hp m) (core O hO p hp k) i := by
  obtain ⟨z,hz⟩:=surface_nonempty (core O hO p hp m) i
  let a:=earlierInclusion _ _ (strict_nested O hO p hp hmn) i ⟨z,hz⟩
  let j:=laterLayerInclusion O hO p hp m hnk i
  let f:=layerToBranch (core O hO p hp m) (core O hO p hp k) i
  have hs:Function.Surjective (FundamentalGroup.map f (j a)):=by
    intro g
    obtain ⟨u,hu⟩:=h a g
    refine ⟨FundamentalGroup.map j a u,?_⟩
    have triangle : FundamentalGroup.map f (j a) (FundamentalGroup.map j a u)=
        FundamentalGroup.map (layerToBranch (core O hO p hp m) (core O hO p hp n) i) a u:=by
      induction u using Path.Homotopic.Quotient.ind with
      | mk q=>rfl
    exact triangle.trans hu
  intro x
  letI:PathConnectedSpace (layer O hO p hp m k i):=isPathConnected_iff_pathConnectedSpace.mp
    (layer_pathConnected O hO p hp m k (lt_of_lt_of_le hmn hnk) i)
  exact GeneratorCoreAmbientBridge.surjective_map_at_path_target f
    (PathConnectedSpace.somePath (j a) x) hs

/-- One n serves every end label and every later basepoint. The source and
target remain the original compact layers and original closed branches. -/
theorem all_ends_uniform_capture (m:ℕ) :
    ∃n:ℕ,m<n ∧ ∀k:ℕ,n≤k → ∀i:Index O,
      LayerCapture (core O hO p hp m) (core O hO p hp k) i := by
  letI:=actualComplementFinite O hO
  letI:Fintype (Index O):=Fintype.ofFinite _
  choose next hnext hcap using one_end_layer_capture O hO p hp m
  let N:=max (m+1) (Finset.univ.sup next)
  have hMN:m<N:=lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_left _ _)
  refine ⟨N,hMN,?_⟩
  intro k hNk i
  have hi:next i≤N:=(Finset.le_sup (f:=next) (Finset.mem_univ i)).trans (le_max_right _ _)
  exact layer_capture_mono O hO p hp m (next i) k (hnext i) (hi.trans hNk) i (hcap i)

end RauzyN4.OriginalEndLayerGenerators
