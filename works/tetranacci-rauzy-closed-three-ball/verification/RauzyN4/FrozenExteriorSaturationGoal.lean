import RauzyN4.OriginalBoundaryLocalH1Certified

/-! Independently frozen statements for actual exterior compression.

Every state is an actual finite connected PL three-dimensional core in the
same open ambient set. An edge contains a genuine essential exterior disk
and the already established handle data; the next carrier is its literal
union. Terminal means that no such exterior disk exists. No ambient
injectivity, compactification, product end, or kernel vanishing is assumed.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ExteriorSaturationGoal

open ActualBoundaryComplexityGoal
set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A genuine finite connected core, entirely in the original ambient set. -/
structure CoreIn (U : Set E) where
  complex : Geometry.SimplicialComplex ℝ E
  finite_faces : complex.faces.Finite
  manifold : IsCombinatorialManifoldWithBoundary 3 complex
  connected : IsConnected complex.space
  inside : complex.space ⊆ U

instance coreFinite {U : Set E} (C : CoreIn U) : Finite C.complex.faces :=
  C.finite_faces.to_subtype

abbrev CoreIn.carrier {U : Set E} (C : CoreIn U) : Set E := C.complex.space

def cost {U : Set E} (C : CoreIn U) : ℕ := boundaryComplexity C.complex

/-- An actual PL disk meeting the whole core only in its essential rim. -/
structure EssentialExteriorDisk {U : Set E} (C : CoreIn U) where
  disk : Set E
  parametrization : (Fin 3 → ℝ) → E
  component : ConnectedComponents (boundaryComplex 3 C.complex).space
  homeomorph : IsPLHomeomorphOn parametrization (stdSimplex ℝ (Fin 3)) disk
  intersection : disk ∩ C.carrier = parametrization '' stdSimplexBoundary 2
  rim : parametrization '' stdSimplexBoundary 2 ⊆
    (connectedComponentComplex (boundaryComplex 3 C.complex) component).space
  essential : ¬ (ContinuousMap.inclusion rim).Nullhomotopic
  inside : disk ⊆ U

/-- The final core admits no actual essential exterior disk in this U. -/
def ExteriorSaturated {U : Set E} (C : CoreIn U) : Prop :=
  ¬ Nonempty (EssentialExteriorDisk C)

/-- The next complex is exactly the complex produced by this actual handle. -/
def ActualExteriorStep {U : Set E} (next current : CoreIn U) : Prop :=
  ∃ (e : EssentialExteriorDisk current)
    (d : ExteriorHandleGoal.ActualExteriorHandleData current.complex
      e.disk U e.parametrization), next.complex = d.complex

/-- A finite sequence retains every genuine exterior step, with its length. -/
inductive ActualExteriorTrace {U : Set E} : CoreIn U → CoreIn U → ℕ → Prop
  | refl (C : CoreIn U) : ActualExteriorTrace C C 0
  | cons {A B C : CoreIn U} {n : ℕ} :
      ActualExteriorStep B A → ActualExteriorTrace B C n →
      ActualExteriorTrace A C (n + 1)

/-- Strict descent for any actual exterior record and its actual essential
rim. The descent itself is not a premise. -/
def FrozenExteriorComplexityGoal : Prop :=
  ∀ (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces],
    IsCombinatorialManifoldWithBoundary 3 N → Module.finrank ℝ E = 3 →
    ∀ (D U : Set E) (r : (Fin 3 → ℝ) → E)
      (d : ExteriorHandleGoal.ActualExteriorHandleData N D U r)
      (c : ConnectedComponents (boundaryComplex 3 N).space)
      (hboundary : r '' stdSimplexBoundary 2 ⊆
        (connectedComponentComplex (boundaryComplex 3 N) c).space),
      ¬ (ContinuousMap.inclusion hboundary).Nullhomotopic →
      letI : Finite d.complex.faces := d.finite_faces.to_subtype
      boundaryComplexity d.complex < boundaryComplexity N

/-- The complete finite saturation target retains the original basepoint
and literal inclusion maps. The remaining kernel is identified, not assumed
to vanish. The ambient image is exactly preserved. -/
def FrozenExteriorSaturationGoal : Prop :=
  ∀ (U : Set E), IsOpen U → Module.finrank ℝ E = 3 →
    ∀ C : CoreIn U, ∃ (n : ℕ) (R : CoreIn U)
      (hCR : C.carrier ⊆ R.carrier),
      ActualExteriorTrace C R n ∧ ExteriorSaturated R ∧
      n + cost R ≤ cost C ∧
      ∀ b : C.carrier,
        let q := FundamentalGroup.map (ContinuousMap.inclusion hCR) b
        let α := FundamentalGroup.map (ContinuousMap.inclusion C.inside) b
        let β := FundamentalGroup.map (ContinuousMap.inclusion R.inside)
          (Set.inclusion hCR b)
        Function.Surjective q ∧ β.comp q = α ∧
        β.range = α.range ∧ β.ker = α.ker.map q ∧
        (Group.IsPerfect α.ker → Group.IsPerfect β.ker)

end RauzyN4.ExteriorSaturationGoal
