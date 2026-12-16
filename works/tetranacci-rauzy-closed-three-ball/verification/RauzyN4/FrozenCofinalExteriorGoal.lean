import RauzyN4.OriginalExteriorCoreCertified

/-! Independent target frozen before the new cofinal producer is imported.
It names the original U and b, literal carriers, genuine compact cofinality,
tail generation, and the whole closed exterior of each actual stage.
No product end, ambient core injection, or kernel stabilization is assumed.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.CofinalExteriorGoal
open RelativeSurfaceGeometry OrdinaryPLCore OriginalExteriorSaturation
open ExteriorSaturationGoal ExteriorBoundaryInjectivity TuckerCompactSurgery
local instance : DecidableEq R3Coordinates := Classical.decEq _
set_option autoImplicit false
set_option Elab.async false

instance generatorCoreFinite {U : Set stablePlane} {b : U}
    (C : GeneratorCore U b) : Finite C.complex.faces := C.finite_faces.to_subtype

def FrozenCofinalExteriorGoal : Prop :=
  ∀ (U : Set stablePlane) (b : U), IsOpen U → IsPathConnected U →
    PolyhedralTucker U → ∀ C₀ : GeneratorCore U b,
    ∃ C : ℕ → GeneratorCore U b,
      plCarrier C₀.complex ⊆ interior (plCarrier (C 0).complex) ∧
      (∀ i, plCarrier (C i).complex ⊆ interior (plCarrier (C (i+1)).complex)) ∧
      (∀ D : Set stablePlane, IsCompact D → D ⊆ U →
        ∃ i, D ⊆ interior (plCarrier (C i).complex)) ∧
      (∀ i, TerminalGeneratorShell.Captures U
        (plCarrier (C i).complex) (plCarrier (C (i+1)).complex)) ∧
      (∀ i, ExteriorSaturated (coordinateCore (C i))) ∧
      ∀ i (c : ConnectedComponents (boundaryComplex 3 (C i).complex).space)
        (x : (connectedComponentComplex (boundaryComplex 3 (C i).complex) c).space),
        Function.Injective (FundamentalGroup.map
          (boundaryComponentExteriorInclusion (C i).complex (C i).manifold
            (by simp [R3Coordinates]) (stableChart '' U)
            (GeneratorCoreAmbientBridge.coordinateInside (C i)) c) x)

end RauzyN4.CofinalExteriorGoal
