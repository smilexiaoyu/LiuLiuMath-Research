import RauzyN4.FrozenExteriorSaturationGoal

/-! Independent goals for whole-core avoidance and exterior incompressibility.
The component and the original exterior inclusion are fixed before the kernel
element.  No shell, exterior disk, compactification, or injectivity is supplied.
The containment proof only types the literal inclusion; the proof module
constructs this containment from the core geometry itself.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ExteriorBoundaryGoal

open ExteriorSaturationGoal
set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

def FrozenCleanExteriorDiskGoal : Prop :=
  ∀ (U : Set E), IsOpen U → Module.finrank ℝ E = 3 →
    ∀ (C : CoreIn U)
      (c : ConnectedComponents (boundaryComplex 3 C.complex).space)
      (hsub : (connectedComponentComplex (boundaryComplex 3 C.complex) c).space ⊆
        U \ interior C.carrier)
      (x : (connectedComponentComplex (boundaryComplex 3 C.complex) c).space)
      (g : FundamentalGroup
        (connectedComponentComplex (boundaryComplex 3 C.complex) c).space x),
      g ≠ 1 → FundamentalGroup.map (ContinuousMap.inclusion hsub) x g = 1 →
      ∃ e : EssentialExteriorDisk C, e.component = c

def FrozenExteriorBoundaryInjectivityGoal : Prop :=
  ∀ (U : Set E), IsOpen U → Module.finrank ℝ E = 3 →
    ∀ C : CoreIn U, ExteriorSaturated C →
      ∀ (c : ConnectedComponents (boundaryComplex 3 C.complex).space)
        (hsub : (connectedComponentComplex (boundaryComplex 3 C.complex) c).space ⊆
          U \ interior C.carrier)
        (x : (connectedComponentComplex (boundaryComplex 3 C.complex) c).space),
        Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hsub) x)

end RauzyN4.ExteriorBoundaryGoal
