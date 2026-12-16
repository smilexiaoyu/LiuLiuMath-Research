import RauzyN4.OriginalBiNetworkKernel

/-! Original-data target for one actual finite PL three-dimensional core
whose literal original-sphere inclusion is surjective and has free kernel.
The free kernel is not asserted trivial. No supplied reduction, capture,
normal form, graph presentation, or unrelated group equivalence occurs
among the inputs. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalFreeKernelCoreGoal
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalLayerPolyhedron OriginalRelativeLayerSource
open OriginalClosedSideGeometry OriginalIncompressibleEndSurfaces MixedCoreGoal
set_option autoImplicit false
set_option Elab.async false
variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}

def originalInside (C : EndSurfaceCore O hO p) (i : Index O)
    (A : MultiCoreIn (endCoordinates C i)) :
    coordinateChart p '' A.carrier ⊆ closedEndBranch C i := by
  rintro x ⟨y, hy, rfl⟩
  exact A.inside hy

def CoreFacts (C D : EndSurfaceCore O hO p) (i : Index O)
    (A : MultiCoreIn (endCoordinates C i)) : Prop :=
  IsConnected A.carrier ∧
    (∃ V : Set R3Coordinates, IsOpen V ∧ rootCoordinates C i ⊆ V ∧
      A.carrier ∩ V = coordinateCarrier C D i ∩ V) ∧
    ∀ x : coordinateChart p '' A.carrier,
      Function.Surjective (FundamentalGroup.map
        (ContinuousMap.inclusion (originalInside C i A)) x) ∧
      IsFreeGroup (FundamentalGroup.map
        (ContinuousMap.inclusion (originalInside C i A)) x).ker

def StageData (O : Set SphereThree) (hO : ControlledDomain O) (p : SphereThree)
    (hp : p ∉ O) (m n : ℕ) : Prop :=
  ∀ i : Index O, ∃ (k : ℕ)
    (A : MultiCoreIn (endCoordinates (sequence O hO p hp m) i)),
    n ≤ k ∧ m < k ∧
      A.carrier ⊆ coordinateCarrier (sequence O hO p hp m) (sequence O hO p hp k) i ∧
      CoreFacts (sequence O hO p hp m) (sequence O hO p hp n) i A

def DomainData (O : Set SphereThree) (hO : ControlledDomain O) (p : SphereThree)
    (hp : p ∉ O) (m : ℕ) : Prop :=
  ∃ N : ℕ, m < N ∧ ∀ n : ℕ, N ≤ n → StageData O hO p hp m n

def FrozenOriginalFreeKernelCore : Prop :=
  ∀ (O : Set SphereThree) (hO : ControlledDomain O) (p : SphereThree) (hp : p ∉ O)
    (m : ℕ), DomainData O hO p hp m

end RauzyN4.OriginalFreeKernelCoreGoal
