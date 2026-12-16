import RauzyN4.OriginalCrossStageCover

/-! A real finite-surface collar of the SAME later original surface,
entirely in the earlier open tail and hence in the original CLOSED end.
The older root has no artificial two-sided collar attached. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalCrossStageCollar
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalFiniteTails OriginalIncompressibleEndSurfaces
open OriginalRegionLayerGeometry OriginalCompactLayer OriginalLayerMaps CrossStageGoal
open OriginalCrossStageCover OriginalSurfaceEssentiality ObstructedEssentialEndGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
local instance : DecidableEq R3Coordinates:=Classical.decEq _
variable {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}

theorem exists_original_late_surface_collar (C D:EndSurfaceCore O hO p)
    (hCD:C.carrier⊆interior D.carrier)(i:Index O):
    Nonempty (ThreeManifold.TwoSidedCollar (rimInclusion C D hCD i)):=by
  let S:=surfaceComplex D i
  let V:Set R3Coordinates:=coordinateChart p ⁻¹' tail O C.carrier i
  have hV:IsOpen V:=((regionOf_open C i).inter hO.open_domain).preimage (coordinateChart_open p).continuous
  have hSV:S.space⊆V:=by
    intro x hx
    exact OriginalSelectedEndNesting.later_surface_in_same_original_tail C D hCD i ⟨x,hx,rfl⟩
  obtain ⟨c⟩:=RootSurfaceCollar.exists_collar S (surface_manifold D i) (by simp [R3Coordinates]) V hV hSV
  let e:=surfaceHomeomorph D i
  let a:surface D i×ℝ≃ₜS.space×ℝ:=e.symm.prodCongr (Homeomorph.refl ℝ)
  let f:surface D i×ℝ→SphereThree:=coordinateChart p ∘ Subtype.val ∘ c.toFun ∘ a
  have hf:IsOpenEmbedding f:=(coordinateChart_open p).comp
    (hV.isOpenEmbedding_subtypeVal.comp (c.isOpenEmbedding_toFun.comp a.isOpenEmbedding))
  let c0:ThreeManifold.TwoSidedCollar (Subtype.val:surface D i→SphereThree):={
    toFun:=f
    isOpenEmbedding_toFun:=hf
    zero_eq:=by
      intro s
      change coordinateChart p (c.toFun (e.symm s,0)).val=s.val
      rw [c.zero_eq]
      exact congrArg Subtype.val (e.apply_symm_apply s) }
  have hr:c0.range⊆closedEndBranch C i:=by
    rintro x ⟨q,rfl⟩
    exact Or.inr (c.toFun (a q)).property
  exact ⟨c0.codRestrict (closedEndBranch C i) hr⟩

end RauzyN4.OriginalCrossStageCollar
