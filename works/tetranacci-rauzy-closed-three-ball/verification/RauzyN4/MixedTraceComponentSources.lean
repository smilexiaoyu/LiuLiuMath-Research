import RauzyN4.MixedTraceNormalReconstruction
import RauzyN4.OriginalCofinalCoreCertified

/-! Exact terminal component interpretation and the actual cofinal instance.

The source sets are the literal fundamental groups of every actual terminal
component, carried to one fixed ambient basepoint by actual paths. The core
generation hypotheses in the abstract reconstruction are discharged from
the already produced original generator cores.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.MixedTraceComponentSources

open MixedCoreGoal MixedTraceCarriedLoops MixedTraceStepImage MixedTraceNormalReconstruction
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Set E}

def componentToAmbient (C : MultiCoreIn U) (a : ConnectedComponents C.carrier) :
    C((connectedComponentComplex C.complex a).space, U) :=
  ContinuousMap.inclusion ((ActualCoreComponents.component_subset C.complex a).trans C.inside)

def componentLoops (C : MultiCoreIn U) (b : U) : Set (FundamentalGroup U b) :=
  {g | ∃ (a : ConnectedComponents C.carrier)
      (x : (connectedComponentComplex C.complex a).space)
      (p : Path b (componentToAmbient C a x))
      (γ : FundamentalGroup (connectedComponentComplex C.complex a).space x),
      transportedMap (componentToAmbient C a) x p γ = g}

/-- The convenience definition by connected subcarriers loses and adds no
loops: it is exactly the set from all actual component group inclusions. -/
theorem componentLoops_eq_carried (C : MultiCoreIn U) (b : U) :
    componentLoops C b = carriedLoops C.carrier C.inside b := by
  apply Subset.antisymm
  · rintro g ⟨a, x, p, γ, rfl⟩
    apply carriedLoops_mono (ActualCoreComponents.component_subset C.complex a)
      ((ActualCoreComponents.component_subset C.complex a).trans C.inside) C.inside b
    exact transported_mem_carried _
      (isConnected_connectedComponentComplex_space C.complex a) _ b x p γ
  · intro g hg
    obtain ⟨a, K, hK, hKA, x, p, γ, hγ⟩ := exists_actual_component_of_carried C b hg
    let j : C(K, (connectedComponentComplex C.complex a).space) := ContinuousMap.inclusion hKA
    let f := componentToAmbient C a
    exact ⟨a, j x, p, FundamentalGroup.map j x γ,
      (transportedMap_comp f j x p γ).trans hγ⟩

/-- Reconstruction with the exact terminal component maps visible. -/
theorem actual_component_normal_generation
    (hU : IsOpen U) (hdim : Module.finrank ℝ E = 3)
    (C : MultiCoreIn U) (hC : IsConnected C.carrier)
    (b : U) (x : C.carrier) (p : Path b (ContinuousMap.inclusion C.inside x))
    (hsurj : Function.Surjective
      (FundamentalGroup.map (ContinuousMap.inclusion C.inside) x)) :
    ∃ (n : ℕ) (T : MultiCoreIn U) (L : List (FundamentalGroup U b)),
      ActualMixedTrace C T n ∧ SupplementedTrace b C T n L ∧
      BiIncompressible hdim T ∧ n + cost T ≤ cost C ∧
      L.length ≤ n ∧ L.length + cost T ≤ cost C ∧
      Subgroup.normalClosure (componentLoops T b ∪ loopSet L) = ⊤ := by
  obtain ⟨n, T, L, ht, hs, hbi, hc, hl, hlc, hg⟩ :=
    terminal_normal_generation hU hdim C hC b x p hsurj
  rw [← componentLoops_eq_carried T b] at hg
  exact ⟨n, T, L, ht, hs, hbi, hc, hl, hlc, hg⟩

open OrdinaryPLCore RelativeSurfaceGeometry ExteriorGeneratorExhaustion
open OriginalCofinalCoreCertified GeneratorCoreAmbientBridge

def coordinateAnchor {V : Set stablePlane} (b : V) : stableChart '' V :=
  ⟨stableChart b.val, ⟨b.val, b.property, rfl⟩⟩

/-- Actual original generator cores supply every abstract generation input;
the fixed coordinate anchor is the image of the same original b. -/
theorem actual_generator_core_normal_reconstruction
    {V : Set stablePlane} {b : V} (hV : IsOpen V) (C : GeneratorCore V b) :
    ∃ (n : ℕ) (T : MultiCoreIn (stableChart '' V))
      (L : List (FundamentalGroup (stableChart '' V) (coordinateAnchor b))),
      ActualMixedTrace (coordinateMultiCore C) T n ∧
      SupplementedTrace (coordinateAnchor b) (coordinateMultiCore C) T n L ∧
      BiIncompressible (by simp [R3Coordinates]) T ∧
      n + cost T ≤ cost (coordinateMultiCore C) ∧
      L.length ≤ n ∧ L.length + cost T ≤ cost (coordinateMultiCore C) ∧
      Subgroup.normalClosure (componentLoops T (coordinateAnchor b) ∪ loopSet L) = ⊤ := by
  exact actual_component_normal_generation
    (stableChart.isOpenMap V hV) (by simp [R3Coordinates])
    (coordinateMultiCore C) (coordinate_connected C)
    (coordinateAnchor b) (coordinateBase C) (Path.refl _) (coordinate_generates C)

/-- This is a theorem about the very core in the already produced cofinal
family. Neither a new core nor a terminal generator premise is supplied. -/
theorem actual_cofinal_stage_normal_reconstruction
    {V : Set stablePlane} {b : V} (F : SaturatedExhaustion V b)
    (hV : IsOpen V) (i : ℕ) :
    ∃ (n : ℕ) (T : MultiCoreIn (stableChart '' V))
      (L : List (FundamentalGroup (stableChart '' V) (coordinateAnchor b))),
      ActualMixedTrace (coordinateMultiCore (F.core i)) T n ∧
      SupplementedTrace (coordinateAnchor b) (coordinateMultiCore (F.core i)) T n L ∧
      BiIncompressible (by simp [R3Coordinates]) T ∧
      n + cost T ≤ cost (coordinateMultiCore (F.core i)) ∧
      L.length ≤ n ∧ L.length + cost T ≤ cost (coordinateMultiCore (F.core i)) ∧
      Subgroup.normalClosure (componentLoops T (coordinateAnchor b) ∪ loopSet L) = ⊤ :=
  actual_generator_core_normal_reconstruction hV (F.core i)

end RauzyN4.MixedTraceComponentSources
