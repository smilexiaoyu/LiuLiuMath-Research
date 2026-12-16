import RauzyN4.OriginalRetractiveLayer

/-! Consume the actual supplied first disk operation from the parent
checkpoint, keep that very next state, and produce a literal retractive
suffix. Not a new unrelated reduction substituted for the given cut. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalRetractiveContinuation
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalLayerPolyhedron OriginalRelativeLayerSource
open OriginalRetainedLayerGoal MixedCoreGoal RelativeInnerCoreGoal BoundaryDeletionRetention
open OriginalRetractiveLayer
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
local instance : DecidableEq R3Coordinates:=Classical.decEq _

theorem finish_original_supplied_cut (O:Set SphereThree)(hO:ControlledDomain O)
    (p:SphereThree)(hp:p∉O)(C D:EndSurfaceCore O hO p)(hCD:C.carrier⊆interior D.carrier)
    (i:Index O)(K:Set R3Coordinates)(h:PerformedOriginalDisk C D i K)(b:coordinateCarrier C D i):
    ∃(T:MultiCoreIn (coordinateCarrier C D i))(B:Set R3Coordinates)(d:Reduction C D i b),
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
  obtain ⟨e,hr,n,hen,het⟩:=RetainedRetractiveTermination.finish_given_step (by simp [R3Coordinates])
    (rootCoordinates C i) N hNc hNs ⟨b.val,hNs.symm.subset b.property⟩ T hstep hret hPT Bᶜ
    hball.isPolyhedron.isClosed.isOpen_compl (fun y hy=>disjoint_right.mp hBS hy) hg
  let d:Reduction C D i b:=⟨⟨⟨N,hNc,hNs,him,e.toResult⟩,e.retention,hNP⟩,hr⟩
  exact ⟨T,B,d,hKB,hball,hBN,hBS,hstep,hret,hg,n,hen,het⟩

end RauzyN4.OriginalRetractiveContinuation
