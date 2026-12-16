import RauzyN4.OriginalRetainedLayerReduction
import RauzyN4.OriginalSuppliedDiskOperation

/-! Finish AFTER the very supplied actual cut, retaining its first step,
support ball and a literal suffix trace. Full reconstruction is performed
from the ORIGINAL connected source, so no generator loss is hidden. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.RetainedCompressionContinuation
open MixedCoreGoal RelativeInnerCoreGoal RelativeInnerPresentation RetainedInnerPresentation
open MixedTraceCarriedLoops MixedTraceStepImage MixedTraceNormalReconstruction MixedTraceComponentSources
open BoundaryDeletionRetention
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
section Generic
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]{U:Set E}

theorem package_terminal_data (hdim:Module.finrank ℝ E=3)(S:Set E)(C:MultiCoreIn U)
    (hc:IsConnected C.carrier)(he:C.carrier=U)(x:C.carrier)
    (n:ℕ)(T:MultiCoreIn U)(ht:ActualMixedTrace C T n)(hret:Retains C.carrier T.carrier)
    (hST:Protected S T)(hI:InnerIncompressible T)
    (V:Set E)(hV:IsOpen V)(hSV:S⊆V)(hg:T.carrier∩V=C.carrier∩V):
    ∃d:RetainedResult S C x,d.steps=n ∧ d.terminal=T:=by
  let b:U:=Set.inclusion C.inside x
  obtain ⟨a,p,L,hL,hlen,hrange⟩:=
    OrdinaryTraceReconstruction.from_connected_source_exact b hc x (Path.refl b) ht
  have hs:Function.Surjective (transportedMap (ContinuousMap.inclusion C.inside) x (Path.refl b)):=
    (fundamentalGroupChangeBasepoint (Path.refl b)).surjective.comp
      (inclusion_surjective_of_equal_carrier he C.inside x)
  refine ⟨{
    steps := n
    terminal := T
    trace := ht
    subset_initial := hret.1
    root_protected := hST
    inner := hI
    cost_bound := MixedCoreSaturationCertified.actual_trace_length_add_final_le_initial hdim ht
    neighborhood := V
    neighborhood_open := hV
    root_inside := hSV
    same_germ := hg
    anchors := a
    connectors := p
    loops := L
    supplement := hL
    loop_count := hlen
    retention := hret
    ordinary_generation := ?_ },rfl,rfl⟩
  exact hrange.symm.trans (MonoidHom.range_eq_top.mpr hs)

theorem finish_given_step (hdim:Module.finrank ℝ E=3)(S:Set E)(C:MultiCoreIn U)
    (hc:IsConnected C.carrier)(he:C.carrier=U)(x:C.carrier)(T:MultiCoreIn U)
    (hstep:ActualComponentMixedStep T C)(hret:Retains C.carrier T.carrier)(hST:Protected S T)
    (V:Set E)(hV:IsOpen V)(hSV:S⊆V)(hg:T.carrier∩V=C.carrier∩V):
    ∃d:RetainedResult S C x,∃n:ℕ,d.steps=n+1 ∧ ActualMixedTrace T d.terminal n:=by
  obtain ⟨n,Z,ht,hretZ,hSZ,hIZ,W,hW,hSW,hw⟩:=
    RetainedRelativeInnerTermination.exists_retained_terminal hdim S T hST
  have heq:Z.carrier∩(V∩W)=C.carrier∩(V∩W):=by
    ext y
    constructor
    · rintro ⟨hy,hv,hw'⟩
      exact ⟨(hg.subset ⟨(hw.subset ⟨hy,hw'⟩).1,hv⟩).1,hv,hw'⟩
    · rintro ⟨hy,hv,hw'⟩
      exact ⟨(hw.symm.subset ⟨(hg.symm.subset ⟨hy,hv⟩).1,hw'⟩).1,hv,hw'⟩
  obtain ⟨d,hn,hd⟩:=package_terminal_data hdim S C hc he x (n+1) Z
    (ActualMixedTrace.cons hstep ht) (retains_trans hret hretZ) hSZ hIZ
    (V∩W) (hV.inter hW) (subset_inter hSV hSW) heq
  exact ⟨d,n,hn,hd.symm ▸ ht⟩
end Generic

open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalLayerPolyhedron OriginalRelativeLayerSource
open OriginalRetainedLayerGoal OriginalRetainedLayerReduction
local instance : DecidableEq R3Coordinates:=Classical.decEq _

theorem finish_original_performed_disk (O:Set SphereThree)(hO:ControlledDomain O)
    (p:SphereThree)(hp:p∉O)(C D:EndSurfaceCore O hO p)(hCD:C.carrier⊆interior D.carrier)
    (i:Index O)(K:Set R3Coordinates)(h:PerformedOriginalDisk C D i K)(b:coordinateCarrier C D i):
    ∃(T:MultiCoreIn (coordinateCarrier C D i))(B:Set R3Coordinates)
      (d:OriginalRetainedLayerReduction.Reduction C D i b),
      K⊆B ∧ IsPLBall 3 B ∧ B⊆d.source.carrier ∧ Disjoint B (rootCoordinates C i) ∧
      ActualComponentMixedStep T d.source ∧ Retains d.source.carrier T.carrier ∧
      T.carrier∩Bᶜ=d.source.carrier∩Bᶜ ∧
      ∃n:ℕ,d.data.steps=n+1 ∧ ActualMixedTrace T d.data.terminal n:=by
  obtain ⟨N,T,B,hNs,hNP,hstep,hret,hball,hKB,hBN,hBS,hg,hPT,_⟩:=h
  obtain ⟨R,_,_,hRc,hRsp,_,_⟩:=OriginalLayerManifold.exists_original_PL_layer C D hp hCD i
  have hNc:IsConnected N.carrier:=(hRsp.trans hNs.symm) ▸ hRc
  have him:coordinateChart p '' N.carrier=OriginalCompactLayer.carrier C D i:=by
    rw [hNs]
    exact coordinate_image C D hp i
  obtain ⟨e,n,hen,het⟩:=finish_given_step (by simp [R3Coordinates]) (rootCoordinates C i) N hNc hNs
    ⟨b.val,hNs.symm.subset b.property⟩ T hstep hret hPT Bᶜ
    hball.isPolyhedron.isClosed.isOpen_compl (fun y hy=>disjoint_right.mp hBS hy) hg
  let d:OriginalRetainedLayerReduction.Reduction C D i b:=⟨⟨N,hNc,hNs,him,e.toResult⟩,e.retention,hNP⟩
  exact ⟨T,B,d,hKB,hball,hBN,hBS,hstep,hret,hg,n,hen,het⟩

end RauzyN4.RetainedCompressionContinuation
