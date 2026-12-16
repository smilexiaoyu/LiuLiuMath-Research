import RauzyN4.ConnectedH0Restriction
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.CochainExcision

/-! Joint degree-one restriction detection for an actual open cover.
This uses the canonical integral cochain model throughout. Neither cover
member, nor the ambient space, is assumed path connected. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.OpenCoverH1Detection
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

theorem open_cover (X : Type) [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hc : U ∪ V = univ) (hconn : IsPathConnected (U ∩ V))
    (z : integralSingularCohomology 1 X)
    (hzU : integralSingularCohomologyMap 1 (singularSubspaceInclusion U) z = 0)
    (hzV : integralSingularCohomologyMap 1 (singularSubspaceInclusion V) z = 0) :
    z = 0 := by
  let I : Set V := subspaceIntersection U V
  letI : PathConnectedSpace (U ∩ V : Set X) :=
    isPathConnected_iff_pathConnectedSpace.mp hconn
  let f : C(↥(U ∩ V), I) :=
    ⟨fun x => ⟨⟨x.val,x.property.2⟩,x.property.1⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  have hf : Function.Surjective f := by
    intro x
    exact ⟨⟨x.val.val,x.property,x.val.property⟩,rfl⟩
  letI : PathConnectedSpace I := hf.pathConnectedSpace f.continuous
  obtain ⟨a,ha⟩ := (integralRelativeCohomology_exact_absolute 1 U z).mp hzU
  let g := integralRelativeCohomologyMap 1 (singularSubspaceInclusion V)
    (subspaceIntersection_mapsTo U V)
  have hn := integralRelativeToAbsoluteCohomology_natural 1
    (singularSubspaceInclusion V) (subspaceIntersection_mapsTo U V)
  have hg : integralRelativeToAbsoluteCohomology 1 I (g a) = 0 := by
    have he := LinearMap.congr_fun hn a
    simpa only [LinearMap.comp_apply,ha,hzV] using he
  have hga : g a = 0 :=
    (relative_to_absolute_one_injective I)
      (hg.trans (map_zero (integralRelativeToAbsoluteCohomology 1 I)).symm)
  have hzero : a = 0 :=
    (integralRelativeCohomologyMap_openExcision 1 U V hU hV hc).injective
      (hga.trans (map_zero g).symm)
  rw [hzero,map_zero] at ha
  exact ha.symm

end RauzyN4.OpenCoverH1Detection
