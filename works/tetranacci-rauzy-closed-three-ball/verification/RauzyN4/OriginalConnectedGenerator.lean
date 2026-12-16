import RauzyN4.FrozenOriginalConnectedGeneratorGoal
import RauzyN4.OriginalCarrierImageMaps

/-! The original path carrier is connected and compact, contains every
terminal component, retains the original root germ, and generates the
SAME original layer and, after capture, the SAME original closed end.
Every component is an actual retract of this carrier. Whole-carrier
injectivity into the end and manifold structure are NOT asserted. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalConnectedGenerator
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalCompactLayer OriginalLayerPolyhedron
open OriginalIncompressibleEndSurfaces OriginalRetractiveLayer OriginalConnectedGeneratorGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
local instance : DecidableEq R3Coordinates:=Classical.decEq _
variable {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}
variable (C D:EndSurfaceCore O hO p)(i:Index O)(b:coordinateCarrier C D i)(d:Reduction C D i b)

theorem original_network_compact:IsCompact (network C D i b d):=
  (RetainedConnectedCarrier.compact d.data).image (coordinateChart_open p).continuous

theorem original_network_pathConnected:IsPathConnected (network C D i b d):=
  (RetainedConnectedCarrier.pathConnected d.data).image (coordinateChart_open p).continuous

theorem original_network_generates_layer (hp:p∉O)(x:network C D i b d):
    Function.Surjective (FundamentalGroup.map (ContinuousMap.inclusion (networkInLayer C D i b d)) x):=by
  have h:=OriginalCarrierImageMaps.image_inclusion_surjective (coordinateChart p)
    (coordinateChart_open p).isEmbedding (RetainedConnectedCarrier.inside d.data)
    (RetainedConnectedCarrier.all_original_basepoints_generate d.data)
  exact OriginalCarrierImageMaps.transport_surjectivity rfl (coordinate_image C D hp i)
    (image_mono (RetainedConnectedCarrier.inside d.data)) (networkInLayer C D i b d) h x

theorem original_piece_retracts_from_network (a:ConnectedComponents d.data.terminal.carrier):
    ∃r:C(network C D i b d,piece C D i b d a),Function.LeftInverse r (Set.inclusion (pieceInNetwork C D i b d a)):=by
  obtain ⟨r,hr⟩:=original_layer_piece_retraction C D i b d a
  refine ⟨r.comp (ContinuousMap.inclusion (networkInLayer C D i b d)),?_⟩
  intro x
  exact hr x

theorem original_piece_in_network_injective (a:ConnectedComponents d.data.terminal.carrier)(x:piece C D i b d a):
    Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion (pieceInNetwork C D i b d a)) x):=by
  obtain ⟨r,hr⟩:=original_piece_retracts_from_network C D i b d a
  exact injective_fundamentalGroup_map_of_leftInverse _ r hr x

theorem original_network_keeps_root_germ:
    ∃V:Set SphereThree,IsOpen V ∧ surface C i⊆V ∧ network C D i b d∩V=carrier C D i∩V:=by
  refine ⟨coordinateChart p '' d.data.neighborhood,
    (coordinateChart_open p).isOpenMap _ d.data.neighborhood_open,
    image_mono d.data.root_inside,?_⟩
  change (coordinateChart p '' RetainedConnectedCarrier.carrier d.data)∩_=_
  rw [←Set.image_inter (coordinateChart_open p).injective,
    RetainedConnectedCarrier.original_root_germ d.data d.source_eq,
    Set.image_inter (coordinateChart_open p).injective,d.source_image]

theorem all_connected_facts (hp:p∉O):ConnectedFacts C D i b d:=
  ⟨original_network_compact C D i b d,original_network_pathConnected C D i b d,
    original_network_generates_layer C D i b d hp,original_piece_retracts_from_network C D i b d,
    original_network_keeps_root_germ C D i b d⟩

theorem original_network_generates_end (hp:p∉O)(hcap:OriginalEndPi1Goal.LayerCapture C D i):
    EndGeneration C D i b d:=by
  intro x
  let j:C(network C D i b d,carrier C D i):=ContinuousMap.inclusion (networkInLayer C D i b d)
  exact CapturedCollarHelpers.composite_map_surjective j (OriginalLayerMaps.layerToBranch C D i) x
    (original_network_generates_layer C D i b d hp x) (hcap (j x))

end RauzyN4.OriginalConnectedGenerator
