import RauzyN4.OriginalOrdinarySourceCertified

/-! Independent literal coverage targets for the same original kernel.

The source family consists of genuine finite PL three-dimensional cores in
the original open side, each geometrically small and with its whole actual
closed-side inclusion nullhomotopic.  Coverage, these geometric sources,
their nullhomotopies and the maps to the kernel are all outputs, never
premises of the coverage goals.  Finite subsets are taken in the literal
original kernel; no finite generation of the entire kernel is asserted.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalKernelCoverageGoal
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal SameKernelCommutatorGoal
open MixedCoreGoal MixedTraceCarriedLoops

set_option autoImplicit false
set_option Elab.async false

/-- One actual source element, with an actual small connected finite PL core,
the entire closed-side nullhomotopy, and its unchanged ambient connector. -/
def actualSmallCoreLoops (inside : Bool) (O : Set Space3)
    (a : ↥(openSide inside ∩ O)) (ε : ℝ) :
    Set (FundamentalGroup ↥(openSide inside ∩ O) a) :=
  {g | ∃ C : MultiCoreIn (openSide inside ∩ O), IsConnected C.carrier ∧
    ∃ c : ↥(closedSide inside ∩ O),
      (∀ z : C.carrier, dist (z : Space3) (c : Space3) < ε) ∧
      ((localInclusion inside O).comp (ContinuousMap.inclusion C.inside)).Nullhomotopic ∧
      ∃ (x : C.carrier) (β : Path a (ContinuousMap.inclusion C.inside x))
        (γ : FundamentalGroup C.carrier x),
        transportedMap (ContinuousMap.inclusion C.inside) x β γ = g}

/-- At every positive geometric scale, all of the same original kernel is
the ordinary generated image of the actual small-core sources. -/
def AllScaleOriginalKernelCoreCoverage : Prop :=
  ∀ (inside : Bool) (O : Set Space3), IsOpen O →
  ∀ (a : ↥(openSide inside ∩ O)) (ε : ℝ), 0 < ε →
    localKernel inside O a = Subgroup.closure (actualSmallCoreLoops inside O a ε)

/-- Every finite subset of the same κ is covered by one finite family of
actual small-core source maps.  The entire image of each map lies in κ,
and every map is the literal inclusion with its produced actual connector.
The finite family depends on the supplied finite subset and scale. -/
def FiniteOriginalKernelCoreCoverage : Prop :=
  ∀ (inside : Bool) (O : Set Space3), IsOpen O →
  ∀ (a : ↥(openSide inside ∩ O)) (ε : ℝ), 0 < ε →
  ∀ S : Finset (localKernel inside O a),
    ∃ (m : ℕ) (C : Fin m → MultiCoreIn (openSide inside ∩ O))
      (centers : Fin m → ↥(closedSide inside ∩ O))
      (anchors : ∀ i, (C i).carrier)
      (connectors : ∀ i, Path a (ContinuousMap.inclusion (C i).inside (anchors i)))
      (φ : ∀ i, FundamentalGroup (C i).carrier (anchors i) →* localKernel inside O a),
      (∀ i, IsConnected (C i).carrier ∧
        (∀ z : (C i).carrier, dist (z : Space3) (centers i : Space3) < ε) ∧
        ((localInclusion inside O).comp (ContinuousMap.inclusion (C i).inside)).Nullhomotopic) ∧
      (∀ i, (localKernel inside O a).subtype.comp (φ i) =
        transportedMap (ContinuousMap.inclusion (C i).inside) (anchors i) (connectors i)) ∧
      ∀ g ∈ S,
        g ∈ Subgroup.closure
          {h | ∃ (i : Fin m) (γ : FundamentalGroup (C i).carrier (anchors i)), φ i γ = h}

def FrozenOriginalKernelCoverageGoal : Prop :=
  AllScaleOriginalKernelCoreCoverage ∧ FiniteOriginalKernelCoreCoverage

end RauzyN4.OriginalKernelCoverageGoal
