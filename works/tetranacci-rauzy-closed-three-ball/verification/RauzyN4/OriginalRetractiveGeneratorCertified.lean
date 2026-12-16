import RauzyN4.OriginalPolyhedralGenerator
import RauzyN4.OriginalRetractiveContinuation

/-! Canonical original result: retained inward-incompressible sphere-
filling pieces that individually RETRACT from the original layer, joined
into one ACTUAL finite-polyhedral generating carrier with the same earlier
root germ, preserved based images, bounded old loop list and all old fill
properties. No full end injectivity or manifold completion is asserted. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalRetractiveGeneratorCertified
open SphericalCoreDomains FiniteCapDecomposition OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalLayerPolyhedron OriginalIncompressibleEndSurfaces
open RetractiveCompressionGoal OriginalConnectedGeneratorGoal PolyhedralGeneratorGoal OriginalPolyhedralGeneratorGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
local instance : DecidableEq R3Coordinates:=Classical.decEq _

theorem original_frozen_shrinking_step:FrozenShrinkingStepRetractions (E:=R3Coordinates):=
  ShrinkingStepRetractions.original_frozen_step

theorem original_frozen_retractive_terminal:FrozenRetainedRetractiveTermination (E:=R3Coordinates):=
  RetainedRetractiveTermination.original_frozen_terminal

theorem original_frozen_connected_carrier:FrozenOriginalConnectedRetraction:=by
  intro O hO p hp C D hCD i b
  obtain ⟨d⟩:=OriginalRetractiveLayer.produce C D hp hCD i b
  exact ⟨d,OriginalConnectedGenerator.all_connected_facts C D i b d hp⟩

theorem original_frozen_finite_polyhedral:FrozenPolyhedralGenerator (E:=R3Coordinates):=
  PolyhedralRetainedGenerator.original_frozen_polyhedral

theorem original_frozen_uniform_polyhedral:FrozenUniformOriginalPolyhedral:=by
  intro O hO p hp hSF hno
  obtain ⟨M,_,hconf⟩:=OriginalGeometricConfinement.eventual_geometric_anchor O hO p hp hno
  refine ⟨M,?_⟩
  intro m hm
  obtain ⟨N,hmN,hcap⟩:=OriginalEndLayerGenerators.all_ends_uniform_capture O hO p hp m
  refine ⟨N,hmN,?_⟩
  intro n hn i
  dsimp only
  intro b
  have hmn:m < n:=lt_of_lt_of_le hmN hn
  let C:=sequence O hO p hp m
  let D:=sequence O hO p hp n
  obtain ⟨d⟩:=OriginalRetractiveLayer.produce C D hp (OriginalLayerExhaustion.strict_nested O hO p hp hmn) i b
  obtain ⟨R⟩:=PolyhedralRetainedGenerator.exists_realization d.data d.source_eq
  have hfill:=OriginalLayerSphereFilling.layer_filling_of_earlier_tail C D hp
    (OriginalTerminalTailFilling.tail_filling_of_confined O hO p hp hSF C (hconf m hm))
  exact ⟨d,R,OriginalPolyhedralGenerator.all_original_facts C D i b d R hp,
    OriginalPolyhedralGenerator.original_end_generation C D i b d R hp (hcap n hn i),
    OriginalRetainedLayerReduction.same_original_filling_retained C D i b d.toRetained,
    OriginalRetainedLayerReduction.original_terminal_filling C D i b d.toRetained hfill,
    OriginalRetainedLayerReduction.every_original_component_fills C D i b d.toRetained hfill,
    OriginalRetainedLayerReduction.original_end_generation C D hp i (hcap n hn i) b d.toRetained,
    OriginalRetainedLayerReduction.relative_loop_budget C D i b d.toRetained⟩

end RauzyN4.OriginalRetractiveGeneratorCertified
