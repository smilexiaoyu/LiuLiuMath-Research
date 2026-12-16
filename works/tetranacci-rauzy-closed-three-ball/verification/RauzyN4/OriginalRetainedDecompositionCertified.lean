import RauzyN4.OriginalRetainedLayerReduction
import RauzyN4.OriginalSuppliedDiskOperation

/-! Every sufficiently late original captured layer of an obstructed
terminal domain now has a bounded actual relative decomposition into
sphere-filling inward-incompressible pieces. Old exact end generation
is retained by the SAME component maps, connectors and bounded loop list. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalRetainedDecompositionCertified
open SphericalCoreDomains FiniteCapDecomposition OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalCompactLayer OriginalLayerPolyhedron OriginalRelativeLayerSource
open OriginalIncompressibleEndSurfaces OriginalRetainedLayerGoal
open RetainedInnerCoreGoal MixedCoreGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
local instance : DecidableEq R3Coordinates:=Classical.decEq _

theorem original_frozen_relative_retention:FrozenRelativeRetainedInnerCore (E:=R3Coordinates):=
  RetainedRelativeInnerTermination.original_frozen_retention

theorem original_frozen_supplied_disk:FrozenOriginalSuppliedDiskOperation:=
  OriginalSuppliedDiskOperation.original_frozen_supplied_disk

theorem original_frozen_uniform_decomposition:FrozenOriginalUniformRetainedDecomposition:=by
  intro O hO p hp hSF hno
  obtain ⟨M,_,hconf⟩:=OriginalGeometricConfinement.eventual_geometric_anchor O hO p hp hno
  refine ⟨M,?_⟩
  intro m hm
  obtain ⟨N,hmN,hcap⟩:=OriginalEndLayerGenerators.all_ends_uniform_capture O hO p hp m
  refine ⟨N,hmN,?_⟩
  intro n hn i b
  have hmn:m < n:=lt_of_lt_of_le hmN hn
  let C:=sequence O hO p hp m
  let D:=sequence O hO p hp n
  have hfill:=OriginalLayerSphereFilling.layer_filling_of_earlier_tail C D hp
    (OriginalTerminalTailFilling.tail_filling_of_confined O hO p hp hSF C (hconf m hm))
  obtain ⟨d⟩:=OriginalRetainedLayerReduction.produce C D hp
    (OriginalLayerExhaustion.strict_nested O hO p hp hmn) i b
  exact ⟨d.toReduction,OriginalRetainedLayerReduction.same_original_filling_retained C D i b d,
    OriginalRetainedLayerReduction.original_terminal_filling C D i b d hfill,
    OriginalRetainedLayerReduction.every_original_component_fills C D i b d hfill,
    OriginalRetainedLayerReduction.original_end_generation C D hp i (hcap n hn i) b d,
    OriginalRetainedLayerReduction.relative_loop_budget C D i b d⟩

end RauzyN4.OriginalRetainedDecompositionCertified
