import RauzyN4.FrozenOriginalNeighborhoodGoal
import RauzyN4.DeformationImageTransport

/-! The already constructed original connected polyhedral generator is
now thickened into a genuine compact connected finite PL THREE-MANIFOLD
with boundary. The old early root is the SAME protected boundary component,
and the old open germ is unchanged. All original end maps remain explicit. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalManifoldNeighborhood
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalLayerPolyhedron OriginalRelativeLayerSource
open OriginalRetractiveLayer PolyhedralGeneratorGoal RelativeNeighborhoodGoal
open OriginalNeighborhoodGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
local instance : DecidableEq R3Coordinates:=Classical.decEq _
variable {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}
variable (C D:EndSurfaceCore O hO p)(i:Index O)(b:coordinateCarrier C D i)
variable (d:Reduction C D i b)(R:Realization d.data){V:Set R3Coordinates}
variable (N:Neighborhood R.carrier d.source.carrier V)

theorem root_germ:N.complex.space∩d.data.neighborhood=d.source.carrier∩d.data.neighborhood:=
  RelativeNeighborhoodConsequences.keeps_root_germ N
    (PolyhedralRetainedGenerator.same_root_germ d.data d.source_eq R)

theorem root_protected:RelativeInnerCoreGoal.Protected (rootCoordinates C i) (core C D i b d R N):=
  RelativeBoundaryProtection.protected_of_shrinking_germ d.source (core C D i b d R N)
    (by simp [R3Coordinates]) (rootCoordinates C i) d.source_protected N.inside
    d.data.neighborhood d.data.neighborhood_open d.data.root_inside (root_germ C D i b d R N)

theorem coordinate_generates_source:∀x:N.complex.space,
    Function.Surjective (FundamentalGroup.map (ContinuousMap.inclusion N.inside) x):=by
  apply RelativeNeighborhoodConsequences.generates_source N (PolyhedralRetainedGenerator.pathConnected d.data R)
  exact OriginalCarrierImageMaps.transport_surjectivity rfl d.source_eq.symm
    R.inside (N.core_inside.trans N.inside) (PolyhedralRetainedGenerator.all_basepoints_generate d.data R)

theorem original_generates_layer:∀x:image C D i b d R N,
    Function.Surjective (FundamentalGroup.map (ContinuousMap.inclusion (inOriginalLayer C D i b d R N)) x):=by
  have h:=OriginalCarrierImageMaps.image_inclusion_surjective (coordinateChart p)
    (coordinateChart_open p).isEmbedding N.inside (coordinate_generates_source C D i b d R N)
  exact OriginalCarrierImageMaps.transport_surjectivity rfl d.source_image
    (image_mono N.inside) (inOriginalLayer C D i b d R N) h

def original_deformation:DifferentialGeometry.Topology.Homotopy.StrongDeformationRetract
    {x:image C D i b d R N|x.val∈OriginalPolyhedralGeneratorGoal.network C D i b d R}:=
  DeformationImageTransport.transport N.core_inside N.deformation (coordinateChart p) (coordinateChart_open p).isEmbedding

theorem all_facts:OriginalFacts C D i b d R N:=
  ⟨RelativeNeighborhoodConsequences.pathConnected N (PolyhedralRetainedGenerator.pathConnected d.data R),
    root_protected C D i b d R N,root_germ C D i b d R N,original_generates_layer C D i b d R N,
    ⟨original_deformation C D i b d R N⟩⟩

theorem original_compact:IsCompact (image C D i b d R N):=
  (RelativeNeighborhoodConsequences.compact N).image (coordinateChart_open p).continuous

theorem original_pathConnected:IsPathConnected (image C D i b d R N):=
  ((all_facts C D i b d R N).1).image (coordinateChart_open p).continuous

theorem original_root_germ:∃U:Set SphereThree,IsOpen U ∧
    surface C i⊆U ∧
    image C D i b d R N∩U=OriginalCompactLayer.carrier C D i∩U:=by
  refine ⟨coordinateChart p '' d.data.neighborhood,
    (coordinateChart_open p).isOpenMap _ d.data.neighborhood_open,image_mono d.data.root_inside,?_⟩
  change (coordinateChart p '' N.complex.space)∩_=_
  rw [←Set.image_inter (coordinateChart_open p).injective,root_germ C D i b d R N,
    Set.image_inter (coordinateChart_open p).injective,d.source_image]

theorem original_generates_end (hcap:OriginalEndPi1Goal.LayerCapture C D i):
    ∀x:image C D i b d R N,Function.Surjective (FundamentalGroup.map
      (ContinuousMap.inclusion (inOriginalEnd C D i b d R N)) x):=by
  intro x
  let j:C(image C D i b d R N,OriginalCompactLayer.carrier C D i):=
    ContinuousMap.inclusion (inOriginalLayer C D i b d R N)
  exact CapturedCollarHelpers.composite_map_surjective j (OriginalLayerMaps.layerToBranch C D i) x
    (original_generates_layer C D i b d R N x) (hcap (j x))

theorem old_piece_retracts (a:ConnectedComponents d.data.terminal.carrier):
    ∃hsub:piece C D i b d a⊆image C D i b d R N,
      ∃r:C(image C D i b d R N,piece C D i b d a),Function.LeftInverse r (Set.inclusion hsub):=by
  let hsub:piece C D i b d a⊆image C D i b d R N:=image_mono
    (((ActualCoreComponents.component_subset d.data.terminal.complex a).trans
      (PolyhedralRetainedGenerator.terminal_subset d.data R)).trans N.core_inside)
  obtain ⟨r,hr⟩:=OriginalRetractiveLayer.original_layer_piece_retraction C D i b d a
  exact ⟨hsub,r.comp (ContinuousMap.inclusion (inOriginalLayer C D i b d R N)),fun x=>hr x⟩

theorem original_frozen_thickening:FrozenOriginalThickening:=by
  intro O hO p hp C D i b d R V hV hPV
  obtain ⟨N⟩:=RelativeNeighborhoodProduction.original_frozen_neighborhood d.source.complex
    d.source.manifold R.carrier V (PolyhedralRetainedGenerator.finite_polyhedron d.data R)
    (R.inside.trans d.source_eq.symm.subset) hV hPV
  exact ⟨N,all_facts C D i b d R N⟩

end RauzyN4.OriginalManifoldNeighborhood
