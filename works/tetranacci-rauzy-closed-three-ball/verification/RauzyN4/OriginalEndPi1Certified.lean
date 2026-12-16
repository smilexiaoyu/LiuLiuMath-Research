import RauzyN4.OriginalEndFixedSourceQuotient
import RauzyN4.OriginalCapturedCleanExhaustion
import RauzyN4.OriginalEndLayerKernel

/-! Original closed ends have finitely generated pi1, actual compact PL generator layers
and exact fixed-source relation kernels. No target finite presentation,
relative product structure, Tucker completion or Bing input is assumed. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology
namespace RauzyN4.OriginalEndPi1Certified
open SphericalCoreDomains OriginalPLSurfaceCore OriginalComplementComponents
open OriginalSurfaceCoreExhaustion OriginalIncompressibleEndSurfaces
open OriginalLayerExhaustion OriginalLayerMaps OriginalEndPi1Goal
open OriginalEndLayerGenerators OriginalCapturedCleanExhaustion
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

theorem original_frozen_closed_end_fg:FrozenOriginalClosedEndFiniteGeneration:=by
  intro O hO p hp C i x
  exact OriginalClosedBranchFG.original_closed_branch_fg C hp i x

theorem original_frozen_uniform_layer_capture:FrozenOriginalUniformEndLayerCapture:=by
  intro O hO p hp m
  exact all_ends_uniform_capture O hO p hp m

theorem original_frozen_captured_clean_exhaustion:FrozenOriginalCapturedCleanExhaustion:=by
  intro O hO p hp
  exact ⟨selectedIndex O hO p hp,rfl,selectedIndex_strictMono O hO p hp,
    consecutive_capture O hO p hp⟩

/-- One later index BEFORE all end labels, basepoints and group elements.
Every fixed finite-layer source also retains its exact original relation kernel. -/
theorem actual_uniform_layers_with_exact_kernels
    (O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O)(m:ℕ) :
    ∃n:ℕ,m<n ∧ ∀k:ℕ,n≤k → ∀i:Index O,∀b:layer O hO p hp m k i,
      Function.Surjective (OriginalEndLayerKernel.branchMap O hO p hp m k i b) ∧
      (OriginalEndLayerKernel.branchMap O hO p hp m k i b).ker=
        ⨆l:{l:ℕ // k≤l},(OriginalEndLayerKernel.transitionMap O hO p hp m k i b l.val l.property).ker := by
  obtain ⟨n,hmn,hn⟩:=all_ends_uniform_capture O hO p hp m
  exact ⟨n,hmn,fun k hnk i b=>⟨hn k hnk i b,
    OriginalEndLayerKernel.exact_fixed_source_kernel O hO p hp m k i b⟩⟩

theorem actual_n4_component_captured_clean_exhaustion
    (q:ℕ)(A:Finset GlobalPairEmbedding.GCell)(hA:∀c∈A,GlobalPairEmbedding.GlobalStops q c)
    (x:stablePlane)(hx:x∈interior (GlobalSafeRemainder.carrier A))(p:SphereThree)
    (hp:p∉R148ActualSphereCompactification.planeToSphere ''
      pathComponentIn (interior (GlobalSafeRemainder.carrier A)) x) :
    let O:=R148ActualSphereCompactification.planeToSphere ''
      pathComponentIn (interior (GlobalSafeRemainder.carrier A)) x
    let hO:=actual_component_controlled q A hA x hx
    ∃E:ℕ→EndSurfaceCore O hO p,
      (∀n,(E n).carrier⊆interior (E (n+1)).carrier) ∧
      (∀K:Set SphereThree,IsCompact K → K⊆O → ∃n,K⊆interior (E n).carrier) ∧
      (∀n,Function.Bijective (surfaceIndex (E n))) ∧
      (∀n,OriginalFiniteTails.filledCore O (E n).carrier=(E n).carrier) ∧
      (∀n i,LayerCapture (E n) (E (n+1)) i) := by
  dsimp only
  let O:=R148ActualSphereCompactification.planeToSphere ''
    pathComponentIn (interior (GlobalSafeRemainder.carrier A)) x
  let hO:=actual_component_controlled q A hA x hx
  exact ⟨capturedCore O hO p hp,capturedCore_nested O hO p hp,
    capturedCore_compact_cofinal O hO p hp,capturedCore_boundary_bijective O hO p hp,
    capturedCore_no_cavities O hO p hp,consecutive_capture O hO p hp⟩

end RauzyN4.OriginalEndPi1Certified
