import RauzyN4.BingLocalHomologySphereNullity
import Mathlib.Geometry.Manifold.HasGroupoid
import Mathlib.Topology.Connected.LocallyConnected

/-!
Research candidate, pending native validation and independent review.
This module is not part of the current B14 48-module scope.

The regularity assumptions needed by the universal-cover bridge are proved
here for actual connected open subsets of Euclidean three-space.  Only the
actual H2 vanishing and actual fundamental-group inclusion remain inputs.
-/

noncomputable section

open Set ContinuousMap
open DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Riemannian.Topology

namespace RauzyN4.BingOpenSetLocalHomologySphereNullity

/-- A nonempty open Euclidean subset has actual contractible chart
neighborhoods, hence is semilocally simply connected. -/
private theorem open_euclidean_semilocallySimplyConnected
    {V : Set (EuclideanSpace ℝ (Fin 3))} (hVo : IsOpen V) [Nonempty V] :
    DifferentialGeometry.Geometry.Riemannian.Topology.SemilocallySimplyConnectedSpace V := by
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) V :=
    hVo.isOpenEmbedding_subtypeVal.singletonChartedSpace
  exact manifold_semilocallySimplyConnectedSpace
    (I := modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3)))

/-- The actual inclusion of two connected open Euclidean subsets kills
every two-sphere when its actual pi-one map vanishes and the source's
actual integral H2 is zero.  The conclusion contracts in V itself. -/
theorem nullhomotopic_inclusion_of_homology_two_eq_zero_and_fundamentalGroup_map_eq_one
    {U V : Set (EuclideanSpace ℝ (Fin 3))}
    (hUo : IsOpen U) (hVo : IsOpen V) (hUc : IsConnected U) (hVc : IsConnected V)
    (hUV : U ⊆ V) (b : U)
    (hH₂ : ∀ c : integralSingularHomology 2 U, c = 0)
    (hπ₁ : ∀ g : FundamentalGroup U b,
      FundamentalGroup.map
        (⟨Set.inclusion hUV, continuous_inclusion hUV⟩ : C(U, V)) b g = 1)
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, U)) :
    ((⟨Set.inclusion hUV, continuous_inclusion hUV⟩ : C(U, V)).comp f).Nullhomotopic := by
  letI : ConnectedSpace U := Subtype.connectedSpace hUc
  letI : LocallyPathConnectedSpace U := hUo.locallyPathConnectedSpace
  letI : PathConnectedSpace U := PathConnectedSpace.of_locallyPathConnectedSpace
  letI : ConnectedSpace V := Subtype.connectedSpace hVc
  letI : LocallyPathConnectedSpace V := hVo.locallyPathConnectedSpace
  letI : DifferentialGeometry.Geometry.Riemannian.Topology.SemilocallySimplyConnectedSpace V :=
    open_euclidean_semilocallySimplyConnected hVo
  exact BingLocalHomologySphereNullity.nullhomotopic_comp_of_homology_two_eq_zero_and_fundamentalGroup_map_eq_one
    ⟨Set.inclusion hUV, continuous_inclusion hUV⟩ b hH₂ hπ₁ f

end RauzyN4.BingOpenSetLocalHomologySphereNullity
