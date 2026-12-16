import RauzyN4.FrozenAmbientCompressionGoal
import RauzyN4.ActualFiniteCompressionChain
import RauzyN4.GeneratorCoreAmbientBridge
import RauzyN4.SurfaceBettiComplexity

/-! Cross-stage consumers: actual ambient images, finite source
traces, and the original n4 generator core at its original anchor.

A finite trace is supplied, not asserted to exist at arbitrary length.
EssentialDiskBridge and the actual boundary modules separately construct
compression disks and identify the entire boundary of the same actual cut. -/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.FiniteCompressionCertified

open HandleReconstructionGoal ExteriorHandlePi1 AmbientCompressionGoal
open ActualAmbientHandleImage ActualFiniteCompressionChain FiniteSourceReplacement
open GeneratorCoreAmbientBridge RelativeSurfaceGeometry OrdinaryPLCore

set_option autoImplicit false
set_option Elab.async false

/-- The independent original-inclusion target is consumed unchanged. -/
theorem original_frozen_goal
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : FrozenAmbientCompressionGoal (E := E) := by
  intro N instN hNc D U r d hNU
  constructor
  · intro c₀ c₁ hne h₀ h₁ b₀ b₁
    obtain ⟨q, _, hq⟩ := separating_map hNc d c₀ c₁ hne h₀ h₁ b₀ b₁
      (ContinuousMap.inclusion hNU)
    exact ⟨q, hq⟩
  · intro hconn b
    exact nonseparating_image d hconn b

section OriginalCore

variable {U : Set stablePlane} {b : U}

local instance coreFinite (C : GeneratorCore U b) : Finite C.complex.faces :=
  C.finite_faces.to_subtype

/-- The initial source lives in the ORIGINAL target group at its fixed
captured anchor. The source point may be chosen after a cut. -/
def initialSource (C : GeneratorCore U b) (x : C.complex.space) :
    Set (FundamentalGroup U b) :=
  basedSource (coreToOriginal C) x (originalAnchorPath C x)

theorem initialSource_generates (C : GeneratorCore U b) (x : C.complex.space) :
    generated [initialSource C x] = ⊤ := by
  exact basedSource_generated_eq_top (coreToOriginal C) x
    (originalAnchorPath C x) (original_generates_at C x)

/-- The existing actual generator core pays initial full generation. Every
supplied finite trace then retains the whole original ambient group; there is
no free ambient-surjectivity or connector-path input. -/
theorem generator_core_finite_trace (C : GeneratorCore U b) (x : C.complex.space)
    {n : ℕ} {L : List (Set (FundamentalGroup U b))}
    (h : Trace n [initialSource C x] L) : generated L = ⊤ :=
  h.generated_eq_top (initialSource_generates C x)

/-- If all final component images are trivial, all retained actual handle
loops still have to be kept: their closure is precisely the original group. -/
theorem generator_core_terminal_loops (C : GeneratorCore U b) (x : C.complex.space)
    {n : ℕ} {components : List (Set (FundamentalGroup U b))}
    {loops : List (FundamentalGroup U b)}
    (h : Trace n [initialSource C x] (components ++ loopSources loops))
    (hcomponents : ∀ s ∈ components, s ⊆ ({1} : Set (FundamentalGroup U b))) :
    Subgroup.closure {γ | γ ∈ loops} = ⊤ := by
  have hgen := generator_core_finite_trace C x h
  rw [generated_components_and_loops components loops hcomponents] at hgen
  exact hgen

/-- Triviality is concluded only after EVERY final source is killed. -/
theorem generator_core_terminal_trivial (C : GeneratorCore U b) (x : C.complex.space)
    {n : ℕ} {L : List (Set (FundamentalGroup U b))}
    (h : Trace n [initialSource C x] L)
    (hL : ∀ s ∈ L, s ⊆ ({1} : Set (FundamentalGroup U b))) :
    Subsingleton (FundamentalGroup U b) :=
  h.trivial_target (initialSource_generates C x) hL

def nonseparatingSources (C : GeneratorCore U b)
    {D V : Set R3Coordinates} {r : (Fin 3 → ℝ) → R3Coordinates}
    (d : InteriorCompressionGoal.ActualInteriorCompressionData C.complex D V r)
    (x : d.cut.space) (ξ : FundamentalGroup C.complex.space (cutInclusion d x)) :
    List (Set (FundamentalGroup U b)) :=
  [basedSource ((coreToOriginal C).comp (cutInclusion d)) x
    (originalAnchorPath C (cutInclusion d x)),
    {fundamentalGroupChangeBasepoint (originalAnchorPath C (cutInclusion d x))
      (FundamentalGroup.map (coreToOriginal C) (cutInclusion d x) ξ)}]

/-- An actual nonseparating cut is performed as the first finite rewrite.
The same original handle loop, original anchor and original U remain visible
in the output, and every later finite trace preserves full generation. -/
theorem generator_core_nonseparating_step (C : GeneratorCore U b)
    {D V : Set R3Coordinates} {r : (Fin 3 → ℝ) → R3Coordinates}
    (d : InteriorCompressionGoal.ActualInteriorCompressionData C.complex D V r)
    (hconn : IsConnected d.cut.space) (x : d.cut.space) :
    ∃ ξ : FundamentalGroup C.complex.space (cutInclusion d x),
      Subgroup.closure (Set.range (FundamentalGroup.map (cutInclusion d) x) ∪ {ξ}) = ⊤ ∧
      Replacement [initialSource C (cutInclusion d x)] (nonseparatingSources C d x ξ) ∧
      ∀ (n : ℕ) (L : List (Set (FundamentalGroup U b))),
        Trace n (nonseparatingSources C d x ξ) L → generated L = ⊤ := by
  obtain ⟨ξ, hξ, hstep⟩ := nonseparating_replacement d hconn x (coreToOriginal C)
    (originalAnchorPath C (cutInclusion d x)) [] []
  have hstep' : Replacement [initialSource C (cutInclusion d x)]
      (nonseparatingSources C d x ξ) := by
    simpa only [initialSource, nonseparatingSources, List.nil_append, List.append_nil]
      using hstep
  refine ⟨ξ, hξ, hstep', ?_⟩
  intro n L htail
  exact generator_core_finite_trace C (cutInclusion d x) (Trace.step hstep' htail)

def separatingSources (C : GeneratorCore U b)
    {D V : Set R3Coordinates} {r : (Fin 3 → ℝ) → R3Coordinates}
    (d : InteriorCompressionGoal.ActualInteriorCompressionData C.complex D V r)
    (c₀ c₁ : ConnectedComponents d.cut.space)
    (x₀ : (connectedComponentComplex d.cut c₀).space)
    (x₁ : (connectedComponentComplex d.cut c₁).space)
    (q : Path (componentInclusion d c₀ x₀) (componentInclusion d c₁ x₁)) :
    List (Set (FundamentalGroup U b)) :=
  [basedSource ((coreToOriginal C).comp (componentInclusion d c₀)) x₀
    (originalAnchorPath C (componentInclusion d c₀ x₀)),
    basedSource ((coreToOriginal C).comp (componentInclusion d c₁)) x₁
      ((originalAnchorPath C (componentInclusion d c₀ x₀)).trans
        (q.map (coreToOriginal C).continuous))]

/-- Both actual separating component images replace the original source;
the same constructed connector is retained and all later finite stages are
controlled at the same original ambient anchor. -/
theorem generator_core_separating_step (C : GeneratorCore U b)
    {D V : Set R3Coordinates} {r : (Fin 3 → ℝ) → R3Coordinates}
    (d : InteriorCompressionGoal.ActualInteriorCompressionData C.complex D V r)
    (c₀ c₁ : ConnectedComponents d.cut.space) (hne : c₀ ≠ c₁)
    (h₀ : ∀ w : CoreBall,
      (simplexPrismHomeomorph d.prism_homeomorph (0, w) : R3Coordinates) ∈
        (connectedComponentComplex d.cut c₀).space)
    (h₁ : ∀ w : CoreBall,
      (simplexPrismHomeomorph d.prism_homeomorph (1, w) : R3Coordinates) ∈
        (connectedComponentComplex d.cut c₁).space)
    (x₀ : (connectedComponentComplex d.cut c₀).space)
    (x₁ : (connectedComponentComplex d.cut c₁).space) :
    ∃ q : Path (componentInclusion d c₀ x₀) (componentInclusion d c₁ x₁),
      Replacement [initialSource C (componentInclusion d c₀ x₀)]
        (separatingSources C d c₀ c₁ x₀ x₁ q) ∧
      ∀ (n : ℕ) (L : List (Set (FundamentalGroup U b))),
        Trace n (separatingSources C d c₀ c₁ x₀ x₁ q) L → generated L = ⊤ := by
  obtain ⟨q, hstep⟩ := separating_replacement (coordinate_connected C) d
    c₀ c₁ hne h₀ h₁ x₀ x₁ (coreToOriginal C)
    (originalAnchorPath C (componentInclusion d c₀ x₀)) [] []
  have hstep' : Replacement [initialSource C (componentInclusion d c₀ x₀)]
      (separatingSources C d c₀ c₁ x₀ x₁ q) := by
    simpa only [initialSource, separatingSources, List.nil_append, List.append_nil]
      using hstep
  refine ⟨q, hstep', ?_⟩
  intro n L htail
  exact generator_core_finite_trace C (componentInclusion d c₀ x₀)
    (Trace.step hstep' htail)

end OriginalCore

section ActualProperDisk

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- The original proper disk constructs its actual cut and both ambient
image conclusions. Covers, image equality and ambient surjectivity are not
assumptions. The core-vs-cut classification is also produced internally. -/
theorem actual_proper_disk_ambient_reconstruction
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (hNc : IsConnected N.space)
    (hdim : Module.finrank ℝ E = 3)
    (c : ConnectedComponents (boundaryComplex 3 N).space)
    (D U : Set E) (r : (Fin 3 → ℝ) → E)
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D)
    (hDN : D ⊆ N.space)
    (hDfront : D ∩ frontier N.space = r '' stdSimplexBoundary 2)
    (hboundary : r '' stdSimplexBoundary 2 ⊆
      (connectedComponentComplex (boundaryComplex 3 N) c).space)
    (hU : IsOpen U) (hNU : N.space ⊆ U) :
    ∃ d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r,
      SeparatingAmbientConclusion d hNU ∧ NonseparatingAmbientConclusion d hNU ∧
      (IsConnected d.cut.space ∨
        ∃ c₀ c₁ : ConnectedComponents d.cut.space, c₀ ≠ c₁ ∧
          (∀ w : CoreBall,
            (simplexPrismHomeomorph d.prism_homeomorph (0, w) : E) ∈
              (connectedComponentComplex d.cut c₀).space) ∧
          (∀ w : CoreBall,
            (simplexPrismHomeomorph d.prism_homeomorph (1, w) : E) ∈
              (connectedComponentComplex d.cut c₁).space)) := by
  obtain ⟨d⟩ := InteriorCompressionCertified.actual_interior_compression
    N hN hNc hdim c D U r hr hDN hDfront hboundary hU hNU
  have h := original_frozen_goal N hNc D U r d hNU
  exact ⟨d, h.1, h.2, actual_cut_connected_or_separating hNc d⟩

end ActualProperDisk

open GlobalPairEmbedding GlobalSafeRemainder GlobalLocalCapture

/-- Original n4 entry: at every original boundary point, on either side and
at every positive requested scale, construct the captured domain and SAME
generator core. Every finite trace starting from that core generates pi_1 of
the original captured domain at the original anchor. Trace existence and
global termination are not assumed conclusions. -/
theorem original_both_sides_finite_compression_invariant
    (central : Z4) (hc : IsA3 central) (inside : Bool)
    (p : stablePlane) (hp : p ∈ frontier (planeTranslate central))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (q : ℕ) (A : Finset GCell) (a : stablePlane) (δ : ℝ),
      0 < δ ∧ (∀ c ∈ A, GlobalStops q c) ∧
      ∃ ha : a ∈ interior (carrier A),
        side central inside ∩ Metric.ball p δ ⊆
          pathComponentIn (interior (carrier A)) a ∧
        pathComponentIn (interior (carrier A)) a ⊆
          side central inside ∩ Metric.ball p ε ∧
        ∃ C : GeneratorCore (pathComponentIn (interior (carrier A)) a)
            ⟨a, mem_pathComponentIn_self ha⟩,
          ∀ (x : C.complex.space) (n : ℕ)
            (L : List (Set (FundamentalGroup
              (pathComponentIn (interior (carrier A)) a)
              ⟨a, mem_pathComponentIn_self ha⟩))),
            Trace n [initialSource C x] L → generated L = ⊤ := by
  obtain ⟨q, A, a, δ, hδ, hA, ha, hcap, hsmall, hC⟩ :=
    original_both_sides_generator_core central hc inside p hp ε hε
  obtain ⟨C⟩ := hC
  refine ⟨q, A, a, δ, hδ, hA, ha, hcap, hsmall, C, ?_⟩
  intro x n L htrace
  exact generator_core_finite_trace C x htrace

end RauzyN4.FiniteCompressionCertified
