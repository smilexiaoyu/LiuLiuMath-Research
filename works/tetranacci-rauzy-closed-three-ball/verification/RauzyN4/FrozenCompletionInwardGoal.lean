import RauzyN4.OriginalSurfaceGermCertified
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Homotopy.Equiv

/-! Frozen target. All motions are constructed from the supplied C0 boundary
charts. No collar, inward homotopy, smoothing, triangulation or retraction
is an input. The original compactification itself remains supplied. -/
noncomputable section
open Set Topology
open scoped ContinuousMap unitInterval
namespace RauzyN4.CompletionInwardGoal
open CompletionGluing CompletionBoundaryCharts
set_option autoImplicit false
set_option Elab.async false

def FrozenRelativeInwardHomotopyGoal : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (c : Completion X),
    BoundaryCharts halfInterior c →
    ∀ N : Set c.Carrier, IsOpen N → c.coreᶜ ⊆ N →
      ∃ H : C(unitInterval × c.Carrier,c.Carrier),
        (∀ x, H (0,x) = x) ∧
        (∀ (t : unitInterval) x, 0 < (t : ℝ) → H (t,x) ∈ c.core) ∧
        (∀ (t : unitInterval) x, x ∈ c.core → H (t,x) ∈ c.core) ∧
        (∀ (t : unitInterval) x, x ∉ N → H (t,x) = x) ∧
        (∀ (t : unitInterval) x, x ∈ N → H (t,x) ∈ N)

/-- The forward map is the exact original open embedding, not an arbitrary
homotopy equivalence between homeomorphism types. -/
def FrozenActualInclusionHomotopyEquivalenceGoal : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (c : Completion X),
    BoundaryCharts halfInterior c →
    ∃ e : X ≃ₕ c.Carrier, e.toFun = c.inclusion

end RauzyN4.CompletionInwardGoal
