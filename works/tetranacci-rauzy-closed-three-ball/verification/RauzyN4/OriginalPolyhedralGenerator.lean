import RauzyN4.FrozenOriginalPolyhedralGoal
import RauzyN4.PolyhedralRetainedGenerator

/-! Actual spherical images of the finite-polyhedron realization. Same
closed initial interlayer, same earlier surface and open germ, all pieces
retained, all piece retractions, and all original based end generators. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalPolyhedralGenerator
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalCompactLayer OriginalLayerPolyhedron OriginalIncompressibleEndSurfaces
open OriginalRetractiveLayer PolyhedralGeneratorGoal OriginalPolyhedralGeneratorGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
local instance : DecidableEq R3Coordinates:=Classical.decEq _
variable {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}
variable (C D:EndSurfaceCore O hO p)(i:Index O)(b:coordinateCarrier C D i)(d:Reduction C D i b)(R:Realization d.data)

theorem all_original_facts (hp:p∉O):Facts C D i b d R:=by
  have hpoly:=PolyhedralRetainedGenerator.finite_polyhedron d.data R
  have hconn:=PolyhedralRetainedGenerator.pathConnected d.data R
  have hsub:=PolyhedralRetainedGenerator.terminal_subset d.data R
  refine ⟨hpoly,hpoly.isCompact.image (coordinateChart_open p).continuous,
    hconn.image (coordinateChart_open p).continuous,hsub,?_,?_,?_⟩
  · have hi:=OriginalCarrierImageMaps.image_inclusion_surjective (coordinateChart p)
      (coordinateChart_open p).isEmbedding R.inside (PolyhedralRetainedGenerator.all_basepoints_generate d.data R)
    exact OriginalCarrierImageMaps.transport_surjectivity rfl (coordinate_image C D hp i)
      (image_mono R.inside) (inLayer C D i b d R) hi
  · intro a
    let hpa:piece C D i b d a⊆network C D i b d R:=
      image_mono ((ActualCoreComponents.component_subset d.data.terminal.complex a).trans hsub)
    obtain ⟨r,hr⟩:=original_layer_piece_retraction C D i b d a
    exact ⟨hpa,r.comp (ContinuousMap.inclusion (inLayer C D i b d R)),fun x=>hr x⟩
  · refine ⟨coordinateChart p '' d.data.neighborhood,
      (coordinateChart_open p).isOpenMap _ d.data.neighborhood_open,
      image_mono d.data.root_inside,?_⟩
    change (coordinateChart p '' R.carrier)∩_=_
    rw [←Set.image_inter (coordinateChart_open p).injective,
      PolyhedralRetainedGenerator.same_root_germ d.data d.source_eq R,
      Set.image_inter (coordinateChart_open p).injective,d.source_image]

theorem original_end_generation (hp:p∉O)(hcap:OriginalEndPi1Goal.LayerCapture C D i):
    EndGeneration C D i b d R:=by
  intro x
  let j:C(network C D i b d R,carrier C D i):=ContinuousMap.inclusion (inLayer C D i b d R)
  exact CapturedCollarHelpers.composite_map_surjective j (OriginalLayerMaps.layerToBranch C D i) x
    ((all_original_facts C D i b d R hp).2.2.2.2.1 x) (hcap (j x))

theorem exact_original_finite_triangulation:
    ∃K:Geometry.SimplicialComplex ℝ R3Coordinates,K.faces.Finite ∧
      K.space=R.carrier ∧ coordinateChart p '' K.space=network C D i b d R:=by
  obtain ⟨K,hK,hKS⟩:=PolyhedralRetainedGenerator.exact_finite_triangulation d.data R
  exact ⟨K,hK,hKS,congrArg (fun S:Set R3Coordinates=>coordinateChart p '' S) hKS⟩

end RauzyN4.OriginalPolyhedralGenerator
