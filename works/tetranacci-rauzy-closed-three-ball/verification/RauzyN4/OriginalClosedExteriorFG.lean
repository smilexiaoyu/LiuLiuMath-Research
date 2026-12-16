import RauzyN4.EndClosedExteriorFG
import RauzyN4.OriginalCleanEndCoresCertified

/-! The open-complement finite-generation input is discharged from the
accepted all-chart polyhedral Tucker tests. Then pass to the literal closed
exterior in the original sphere, including every boundary point. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalClosedExteriorFG
open SphericalCoreDomains OriginalPLSurfaceCore OriginalIncompressibleEndSurfaces
open OrdinaryPLCore ActualPLCoreTransfer EndClosedExteriorFG
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
variable {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}

def coordinateDomain (O:Set SphereThree)(p:SphereThree):Set R3Coordinates:=coordinateChart p ⁻¹' O

def coordinateMultiCore (C:EndSurfaceCore O hO p) : MixedCoreGoal.MultiCoreIn (coordinateDomain O p) where
  complex:=C.complex
  finite_faces:=C.finite_faces
  manifold:=C.manifold
  inside:=fun _ hx=>C.inside ⟨_,hx,rfl⟩

theorem open_coordinate_exterior_fg (C:EndSurfaceCore O hO p) (hp:p∉O)
    (x:↥(coordinateDomain O p∩C.complex.spaceᶜ)) :
    Group.FG (FundamentalGroup ↥(coordinateDomain O p∩C.complex.spaceᶜ) x) := by
  let V:=chartDomain O p
  let K:=plCarrier C.complex
  have hKV:K⊆V:=by
    intro z hz
    apply C.inside
    refine ⟨stableChart z,?_,?_⟩
    · rw [←GeneratorCoreAmbientBridge.stableChart_image_plCarrier C.complex]
      exact ⟨z,hz,rfl⟩
    · simp only [coordinateChart,Function.comp_apply,stableChart.symm_apply_apply]
  have hfg:∀b:↥(V∩Kᶜ),Group.FG (FundamentalGroup ↥(V∩Kᶜ) b):=
    controlled_all_charts O hO p hp K (plCarrier_polyhedral C.complex) hKV
  have he:stableChart '' (V∩Kᶜ)=coordinateDomain O p∩C.complex.spaceᶜ:=by
    ext z
    constructor
    · rintro ⟨y,⟨hy,hn⟩,rfl⟩
      refine ⟨?_,?_⟩
      · simpa only [V,chartDomain,coordinateDomain,mem_preimage,coordinateChart,Function.comp_apply,
          stableChart.symm_apply_apply] using hy
      · intro hm
        apply hn
        change y∈stableChart.symm '' C.complex.space
        exact ⟨stableChart y,hm,stableChart.symm_apply_apply y⟩
    · rintro ⟨hz,hn⟩
      refine ⟨stableChart.symm z,⟨hz,?_⟩,stableChart.apply_symm_apply z⟩
      intro hk
      have hh:stableChart (stableChart.symm z)∈C.complex.space:=by
        rw [←GeneratorCoreAmbientBridge.stableChart_image_plCarrier C.complex]
        exact ⟨stableChart.symm z,hk,rfl⟩
      exact hn (by simpa only [stableChart.apply_symm_apply] using hh)
  exact fg_homeomorph ((stableChart.image (V∩Kᶜ)).trans (Homeomorph.setCongr he)) hfg x

theorem closed_coordinate_exterior_fg (C:EndSurfaceCore O hO p) (hp:p∉O)
    (x:↥(coordinateDomain O p∩(interior C.complex.space)ᶜ)) :
    Group.FG (FundamentalGroup ↥(coordinateDomain O p∩(interior C.complex.space)ᶜ) x) :=
  EndClosedExteriorFG.closed_exterior_fg (by simp [R3Coordinates])
    (hO.open_domain.preimage (coordinateChart_open p).continuous)
    (coordinateMultiCore C) (open_coordinate_exterior_fg C hp) x

theorem original_closed_exterior_fg (C:EndSurfaceCore O hO p) (hp:p∉O)
    (x:↥(O∩(interior C.carrier)ᶜ)) :
    Group.FG (FundamentalGroup ↥(O∩(interior C.carrier)ᶜ) x) := by
  let e:↥(coordinateDomain O p∩(interior C.complex.space)ᶜ)≃ₜ↥(O∩(interior C.carrier)ᶜ):=
    ((coordinateChart_open p).isEmbedding.homeomorphImage _).trans
      (Homeomorph.setCongr (image_closed_exterior C hp))
  exact fg_homeomorph e (closed_coordinate_exterior_fg C hp) x

end RauzyN4.OriginalClosedExteriorFG
