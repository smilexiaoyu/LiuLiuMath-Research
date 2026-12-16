import RauzyN4.OriginalExteriorCoreCertified

/-! Independent whole-core mixed-compression target.

A state is one actual finite PL three-manifold in the fixed original open
set, and may have several components.  Each edge operates on one of its
actual connected components and retains the complete actual complement.
Both sides of an interior separating cut remain in the next carrier.
The edge contains no cost-decrease premise.  No whole-core inclusion or
reconstruction-loop injectivity is assumed or asserted.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.MixedCoreGoal

open ActualBoundaryComplexityGoal
set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- One finite actual manifold, including every one of its components. -/
structure MultiCoreIn (U : Set E) where
  complex : Geometry.SimplicialComplex ℝ E
  finite_faces : complex.faces.Finite
  manifold : IsCombinatorialManifoldWithBoundary 3 complex
  inside : complex.space ⊆ U

instance multiCoreFinite {U : Set E} (C : MultiCoreIn U) : Finite C.complex.faces :=
  C.finite_faces.to_subtype

abbrev MultiCoreIn.carrier {U : Set E} (C : MultiCoreIn U) : Set E := C.complex.space

def cost {U : Set E} (C : MultiCoreIn U) : ℕ := boundaryComplexity C.complex

def InnerIncompressible {U : Set E} (C : MultiCoreIn U) : Prop :=
  ∀ (c : ConnectedComponents (boundaryComplex 3 C.complex).space)
    (x : (connectedComponentComplex (boundaryComplex 3 C.complex) c).space),
    Function.Injective (FundamentalGroup.map
      (EssentialDiskGoal.boundaryComponentInclusion C.complex c) x)

def OuterIncompressible {U : Set E} (hdim : Module.finrank ℝ E = 3)
    (C : MultiCoreIn U) : Prop :=
  ∀ (c : ConnectedComponents (boundaryComplex 3 C.complex).space)
    (x : (connectedComponentComplex (boundaryComplex 3 C.complex) c).space),
    Function.Injective (FundamentalGroup.map
      (ExteriorBoundaryInjectivity.boundaryComponentExteriorInclusion
        C.complex C.manifold hdim U C.inside c) x)

/-- Both maps concern each boundary component of the very same whole core.
The exterior is U minus the interior of the whole carrier, including siblings. -/
def BiIncompressible {U : Set E} (hdim : Module.finrank ℝ E = 3)
    (C : MultiCoreIn U) : Prop := InnerIncompressible C ∧ OuterIncompressible hdim C

/-- One genuine component surgery, with all other components retained.
Outer thickening occurs inside `U \ B.space`, so the added handle cannot
meet any untouched component.  Inner edges retain the paid reconstruction
statements, including the nonseparating additional-loop conclusion. -/
def ActualComponentMixedStep {U : Set E} (next current : MultiCoreIn U) : Prop :=
  ∃ (a : ConnectedComponents current.carrier)
    (B : Geometry.SimplicialComplex ℝ E) (_hBfin : B.faces.Finite),
    let A := connectedComponentComplex current.complex a
    letI : Finite A.faces := (connectedComponentComplex_faces_finite current.complex a).to_subtype
    IsCombinatorialManifoldWithBoundary 3 B ∧ B.space = current.carrier \ A.space ∧
    ∃ (c : ConnectedComponents (boundaryComplex 3 A).space)
      (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧
      ∃ hboundary : r '' stdSimplexBoundary 2 ⊆
          (connectedComponentComplex (boundaryComplex 3 A) c).space,
        ¬ (ContinuousMap.inclusion hboundary).Nullhomotopic ∧
        ((D ⊆ A.space ∧ D ∩ frontier A.space = r '' stdSimplexBoundary 2 ∧
          ∃ d : InteriorCompressionGoal.ActualInteriorCompressionData A D U r,
            HandleReconstructionGoal.SeparatingConclusion d ∧
            HandleReconstructionGoal.NonseparatingConclusion d ∧
            next.carrier = d.cut.space ∪ B.space) ∨
         (D ∩ current.carrier = r '' stdSimplexBoundary 2 ∧ D ⊆ U ∧
          ∃ d : ExteriorHandleGoal.ActualExteriorHandleData A D (U \ B.space) r,
            next.carrier = d.complex.space ∪ B.space))

/-- The original starting core is retained as the first state; every actual
interior/exterior edge is retained, with its actual finite count. -/
inductive ActualMixedTrace {U : Set E} : MultiCoreIn U → MultiCoreIn U → ℕ → Prop
  | refl (C : MultiCoreIn U) : ActualMixedTrace C C 0
  | cons {A B C : MultiCoreIn U} {n : ℕ} :
      ActualComponentMixedStep B A → ActualMixedTrace B C n →
      ActualMixedTrace A C (n + 1)

/-- No terminal state, clean disk, boundary partition, cost inequality,
finite trace or bi-incompressibility assertion is supplied as an input. -/
def FrozenMixedCoreGoal : Prop :=
  ∀ (U : Set E), IsOpen U → ∀ hdim : Module.finrank ℝ E = 3,
    ∀ C : MultiCoreIn U, ∃ (n : ℕ) (T : MultiCoreIn U),
      ActualMixedTrace C T n ∧ BiIncompressible hdim T ∧ n + cost T ≤ cost C

end RauzyN4.MixedCoreGoal
