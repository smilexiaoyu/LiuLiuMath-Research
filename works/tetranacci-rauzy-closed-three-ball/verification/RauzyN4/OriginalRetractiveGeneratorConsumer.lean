import RauzyN4.RetractivePolyhedralCapLeaves

/-! Independent original-object consumers: no conversion of a generating
finite polyhedron into an injective core, and no conversion into a manifold. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalRetractiveGeneratorConsumer
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion OriginalComplementComponents
open OriginalCompactLayer OriginalLayerPolyhedron OriginalRetractiveLayer OriginalIncompressibleEndSurfaces
open RetractiveCompressionGoal OriginalConnectedGeneratorGoal PolyhedralGeneratorGoal OriginalPolyhedralGeneratorGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
local instance : DecidableEq R3Coordinates:=Classical.decEq _

theorem consume_frozen_step:FrozenShrinkingStepRetractions (E:=R3Coordinates):=
  OriginalRetractiveGeneratorCertified.original_frozen_shrinking_step

theorem consume_frozen_terminal:FrozenRetainedRetractiveTermination (E:=R3Coordinates):=
  OriginalRetractiveGeneratorCertified.original_frozen_retractive_terminal

theorem consume_frozen_connected:FrozenOriginalConnectedRetraction:=
  OriginalRetractiveGeneratorCertified.original_frozen_connected_carrier

theorem consume_frozen_polyhedral:FrozenPolyhedralGenerator (E:=R3Coordinates):=
  OriginalRetractiveGeneratorCertified.original_frozen_finite_polyhedral

theorem consume_frozen_uniform_original:FrozenUniformOriginalPolyhedral:=
  OriginalRetractiveGeneratorCertified.original_frozen_uniform_polyhedral

variable {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}
variable (C D:EndSurfaceCore O hO p)(i:Index O)(b:coordinateCarrier C D i)(d:Reduction C D i b)(R:Realization d.data)

theorem consume_original_component_retraction (a:ConnectedComponents d.data.terminal.carrier):
    ∃r:C(carrier C D i,piece C D i b d a),Function.LeftInverse r (Set.inclusion (piece_in_layer C D i b d a)):=
  original_layer_piece_retraction C D i b d a

theorem consume_original_component_homotopies (a:ConnectedComponents d.data.terminal.carrier)
    (x:piece C D i b d a)(u v:Path x x):
    (u.map (continuous_inclusion (piece_in_layer C D i b d a))).Homotopic
      (v.map (continuous_inclusion (piece_in_layer C D i b d a))) ↔ u.Homotopic v:=
  original_piece_homotopies_reflected C D i b d a x u v

theorem consume_exact_finite_triangulation:
    ∃K:Geometry.SimplicialComplex ℝ R3Coordinates,K.faces.Finite ∧ K.space=R.carrier ∧
      coordinateChart p '' K.space=OriginalPolyhedralGeneratorGoal.network C D i b d R:=
  OriginalPolyhedralGenerator.exact_original_finite_triangulation C D i b d R

theorem consume_same_old_based_generators:
    FinitePathCarrierGroups.generators (RetainedConnectedCarrier.pieceSet d.data)
      (RetainedConnectedCarrier.pieceInside d.data)
      (Set.inclusion d.source.inside ⟨b.val,d.source_eq.symm.subset b.property⟩)
      d.data.anchors R.connectors R.loops=
    RelativeInnerPresentation.generators d.data.terminal b d.data.anchors d.data.connectors d.data.loops:=
  PolyhedralRetainedGenerator.same_generator_set d.data R

theorem consume_original_end_generation (hp:p∉O)(hcap:OriginalEndPi1Goal.LayerCapture C D i):
    OriginalPolyhedralGeneratorGoal.EndGeneration C D i b d R:=
  OriginalPolyhedralGenerator.original_end_generation C D i b d R hp hcap

theorem consume_every_piece_filling (hfill:OriginalLateLayerFillingGoal.LayerSphereFilling C D):
    ∀a:ConnectedComponents d.data.terminal.carrier,
      RetainedChartFillings.ChartSphereFilling p (connectedComponentComplex d.data.terminal.complex a).space:=
  OriginalRetainedLayerReduction.every_original_component_fills C D i b d.toRetained hfill

end RauzyN4.OriginalRetractiveGeneratorConsumer
