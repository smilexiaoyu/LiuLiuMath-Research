import RauzyN4.OriginalOuterFilledSaturated
import RauzyN4.FrozenOriginalFreeKernelCoreGoal

/-!
Independent original-data goal for a genuine faithful compact core of
each sufficiently late original end.  Injectivity and surjectivity refer
to the SAME literal original-sphere inclusion, at every source basepoint.
No least-cost state, subgroup support, cut, group detector or filling
operation is an input to this goal.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalFaithfulCoreGoal

open SphericalCoreDomains FiniteCapDecomposition OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalLayerPolyhedron OriginalRelativeLayerSource
open OriginalClosedSideGeometry OriginalIncompressibleEndSurfaces
open MixedCoreGoal RelativeInnerCoreGoal GeometricEngulfingGoal

set_option autoImplicit false
set_option Elab.async false
local instance : DecidableEq R3Coordinates := Classical.decEq _

variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}

def CoreFacts (C D : EndSurfaceCore O hO p) (i : Index O)
    (A : MultiCoreIn (endCoordinates C i)) : Prop :=
  IsConnected A.carrier ∧
    Protected (rootCoordinates C i) A ∧
    RetainedChartFillings.ChartSphereFilling p A.carrier ∧
    BiIncompressible (by simp [R3Coordinates]) A ∧
    (∃ V : Set R3Coordinates, IsOpen V ∧ rootCoordinates C i ⊆ V ∧
      A.carrier ∩ V = coordinateCarrier C D i ∩ V) ∧
    ∀ x : coordinateChart p '' A.carrier,
      Function.Bijective (FundamentalGroup.map
        (ContinuousMap.inclusion (OriginalFreeKernelCoreGoal.originalInside C i A)) x)

def StageData (O : Set SphereThree) (hO : ControlledDomain O) (p : SphereThree)
    (hp : p ∉ O) (n : ℕ) : Prop :=
  ∀ i : Index O, ∀ b : surface (sequence O hO p hp n) i,
    ∃ (m k : ℕ) (A : MultiCoreIn (endCoordinates (sequence O hO p hp n) i)),
      n < m ∧ m ≤ k ∧
      A.carrier ⊆ coordinateCarrier (sequence O hO p hp n) (sequence O hO p hp k) i ∧
      RelativeCavityHull.filled
        (coordinateCarrier (sequence O hO p hp n) (sequence O hO p hp k) i)
        A.carrier = A.carrier ∧
      CoreFacts (sequence O hO p hp n) (sequence O hO p hp m) i A

def DomainData (O : Set SphereThree) (hO : ControlledDomain O) (p : SphereThree)
    (hp : p ∉ O) (N : ℕ) : Prop :=
  ∀ n : ℕ, N ≤ n → StageData O hO p hp n

def FrozenOriginalFaithfulCompactCore : Prop :=
  ∀ (O : Set SphereThree) (hO : ControlledDomain O) (p : SphereThree) (hp : p ∉ O),
    ChartwiseSphereFilling O → ¬ BallEngulfing O p →
      ∃ N : ℕ, DomainData O hO p hp N

end RauzyN4.OriginalFaithfulCoreGoal
