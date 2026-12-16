import RauzyN4.ConnectedGeneratorShell

/-! Cofinal exterior-saturated generator shells with their actual local traces.

Each stage first takes a connected ordinary shell containing the preceding
core and the next prescribed compact set.  It then performs actual exterior
saturation.  The saturation input, output, trace and length are chosen once
and retained in the sequence.  The global bonding maps are nested literal
inclusions; only each finite local saturation has a complexity-decrease bound.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ExteriorGeneratorExhaustion

open OrdinaryPLCore RelativeSurfaceGeometry OriginalExteriorSaturation
open ExteriorSaturationGoal TerminalGeneratorShell TuckerCompactSurgery
open ConnectedGeneratorShell
local instance : DecidableEq R3Coordinates := Classical.decEq _
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- The terminal generator has exactly the terminal coordinate core. -/
@[simp] theorem coordinateCore_enlargedGeneratorCore
    {U : Set stablePlane} {b : U} (C : GeneratorCore U b)
    (R : CoreIn (stableChart '' U)) (hCR : C.complex.space ⊆ R.carrier) :
    coordinateCore (enlargedGeneratorCore C R hCR) = R := by
  rfl

/-- One actual saturation, at the unchanged original anchor.  In particular,
the input and its true trace are retained rather than selected after the fact. -/
structure SaturationStage (U : Set stablePlane) (b : U) where
  input : GeneratorCore U b
  core : GeneratorCore U b
  steps : ℕ
  input_subset : input.complex.space ⊆ core.complex.space
  trace : ActualExteriorTrace (coordinateCore input) (coordinateCore core) steps
  saturated : ExteriorSaturated (coordinateCore core)
  local_bound : steps + cost (coordinateCore core) ≤ cost (coordinateCore input)
  maps : OriginalMapInvariants input (coordinateCore core) input_subset

/-- Store the actual output of the paid finite-saturation producer. -/
def stageOfTerminal
    {U : Set stablePlane} {b : U} (C : GeneratorCore U b)
    (R : CoreIn (stableChart '' U)) (n : ℕ) (hCR : C.complex.space ⊆ R.carrier)
    (htrace : ActualExteriorTrace (coordinateCore C) R n)
    (hsat : ExteriorSaturated R) (hbound : n + cost R ≤ cost (coordinateCore C))
    (hmaps : OriginalMapInvariants C R hCR) : SaturationStage U b where
  input := C
  core := enlargedGeneratorCore C R hCR
  steps := n
  input_subset := hCR
  trace := by simpa only [coordinateCore_enlargedGeneratorCore] using htrace
  saturated := by simpa only [coordinateCore_enlargedGeneratorCore] using hsat
  local_bound := by simpa only [coordinateCore_enlargedGeneratorCore] using hbound
  maps := by simpa only [coordinateCore_enlargedGeneratorCore] using hmaps

/-- The whole previous core and prescribed compact set enter the interior
of the actual saturation input.  Tail capture survives both connected
enlargement and the subsequent real exterior handles. -/
theorem exists_stage_after
    {U : Set stablePlane} {b : U} (C : GeneratorCore U b)
    (hU : IsOpen U) (hconn : IsPathConnected U) (hT : PolyhedralTucker U)
    (D : Set stablePlane) (hD : IsCompact D) (hDU : D ⊆ U) :
    ∃ S : SaturationStage U b,
      plCarrier C.complex ∪ D ⊆ interior (plCarrier S.input.complex) ∧
      Captures U (plCarrier C.complex) (plCarrier S.input.complex) ∧
      plCarrier C.complex ∪ D ⊆ interior (plCarrier S.core.complex) ∧
      Captures U (plCarrier C.complex) (plCarrier S.core.complex) := by
  obtain ⟨N, hlarge, hcap⟩ :=
    exists_connected_generator_shell C hU hconn hT D hD hDU
  obtain ⟨n, R, hNR, htrace, hsat, hbound, hmaps, hgen⟩ :=
    actual_generator_core_saturation N hU
  let S : SaturationStage U b := stageOfTerminal N R n hNR htrace hsat hbound hmaps
  have hNS : plCarrier N.complex ⊆ plCarrier S.core.complex :=
    originalSubset N R hNR
  exact ⟨S, hlarge, hcap, hlarge.trans (interior_mono hNS),
    captures_mono U (plCarrier C.complex) (plCarrier N.complex)
      (plCarrier S.core.complex) hNS hcap⟩

/-- A global cofinal family of actual saturated cores in one U, all at the
same original b.  The finite traces are local to their recorded inputs;
no global complexity monotonicity or product-end assertion is included. -/
structure SaturatedExhaustion (U : Set stablePlane) (b : U) where
  core : ℕ → GeneratorCore U b
  input : ℕ → GeneratorCore U b
  steps : ℕ → ℕ
  input_subset : ∀ i, (input i).complex.space ⊆ (core i).complex.space
  trace : ∀ i, ActualExteriorTrace (coordinateCore (input i))
    (coordinateCore (core i)) (steps i)
  saturated : ∀ i, ExteriorSaturated (coordinateCore (core i))
  local_bound : ∀ i, steps i + cost (coordinateCore (core i)) ≤
    cost (coordinateCore (input i))
  maps : ∀ i, OriginalMapInvariants (input i) (coordinateCore (core i)) (input_subset i)
  input_nested : ∀ i, plCarrier (core i).complex ⊆
    interior (plCarrier (input (i + 1)).complex)
  input_captures : ∀ i, Captures U (plCarrier (core i).complex)
    (plCarrier (input (i + 1)).complex)
  nested : ∀ i, plCarrier (core i).complex ⊆ interior (plCarrier (core (i + 1)).complex)
  covers : (⋃ i, plCarrier (core i).complex) = U
  captures : ∀ i, Captures U (plCarrier (core i).complex) (plCarrier (core (i + 1)).complex)
  base_interior : ∀ i, b.val ∈ interior (plCarrier (core i).complex)

namespace SaturatedExhaustion

variable {U : Set stablePlane} {b : U} (F : SaturatedExhaustion U b)

def carrier (i : ℕ) : Set stablePlane := plCarrier (F.core i).complex

/-- Forgetting the extra paid geometry gives exactly the accepted ordinary
generator-shell exhaustion, with the same actual carriers and captures. -/
def toExhaustion : TerminalShellExhaustion.Exhaustion U where
  complex := fun i => (F.core i).complex
  finite_faces := fun i => (F.core i).finite_faces
  manifold := fun i => (F.core i).manifold
  compact := fun i => (F.core i).compact
  inside := fun i => (F.core i).inside
  nested := F.nested
  covers := F.covers
  captures := F.captures

@[simp] theorem toExhaustion_carrier (i : ℕ) : F.toExhaustion.carrier i = F.carrier i := rfl

theorem monotone_carrier : Monotone F.carrier := F.toExhaustion.monotone_carrier

theorem interior_covers : (⋃ i, interior (F.carrier i)) = U := F.toExhaustion.interior_covers

/-- Every compact set is captured in an actual stage interior. -/
theorem compact_cofinal (D : Set stablePlane) (hD : IsCompact D) (hDU : D ⊆ U) :
    ∃ i : ℕ, D ⊆ interior (F.carrier i) :=
  F.toExhaustion.compact_cofinal D hD hDU

/-- Every later actual window still carries the whole fixed original tail. -/
theorem all_later_capture (i j : ℕ) (hij : i + 1 ≤ j) :
    Captures U (F.carrier i) (F.carrier j) :=
  F.toExhaustion.all_later_capture i j hij

end SaturatedExhaustion

/-- Construct the entire cofinal saturated family.  All saturation records
come from the one recursively selected stage sequence; no trace is reselected
after its endpoint is fixed.  The given original generator is retained in
the interior of the first output, and every output has the same anchor b. -/
theorem exists_saturated_exhaustion
    {U : Set stablePlane} {b : U} (C : GeneratorCore U b)
    (hU : IsOpen U) (hconn : IsPathConnected U) (hT : PolyhedralTucker U) :
    ∃ F : SaturatedExhaustion U b,
      plCarrier C.complex ⊆ interior (F.carrier 0) := by
  letI : LocallyCompactSpace stablePlane := stableChart.isOpenEmbedding.locallyCompactSpace
  letI : LocallyCompactSpace U := hU.locallyCompactSpace
  letI : SecondCountableTopology stablePlane := stableChart.isEmbedding.secondCountableTopology
  let D : ℕ → Set stablePlane := fun i => Subtype.val '' compactCovering U i
  have hD (i : ℕ) : IsCompact (D i) :=
    (isCompact_compactCovering U i).image continuous_subtype_val
  have hDU (i : ℕ) : D i ⊆ U := by
    rintro x ⟨y, hy, rfl⟩
    exact y.property
  obtain ⟨start, hstartInput, hstartInputCapture, hstartLarge, hstartCapture⟩ :=
    exists_stage_after C hU hconn hT ∅ isCompact_empty (Set.empty_subset U)
  have hstep (i : ℕ) (S : SaturationStage U b) :
      ∃ T : SaturationStage U b,
        plCarrier S.core.complex ∪ D i ⊆ interior (plCarrier T.input.complex) ∧
        Captures U (plCarrier S.core.complex) (plCarrier T.input.complex) ∧
        plCarrier S.core.complex ∪ D i ⊆ interior (plCarrier T.core.complex) ∧
        Captures U (plCarrier S.core.complex) (plCarrier T.core.complex) :=
    exists_stage_after S.core hU hconn hT (D i) (hD i) (hDU i)
  choose next hnextInput hnextInputCapture hnextLarge hnextCapture using hstep
  let seq : ℕ → SaturationStage U b := Nat.rec start (fun i S => next i S)
  have hnested (i : ℕ) : plCarrier (seq i).core.complex ⊆
      interior (plCarrier (seq (i + 1)).core.complex) :=
    Set.subset_union_left.trans (hnextLarge i (seq i))
  have hcover : (⋃ i, plCarrier (seq i).core.complex) = U := by
    apply Set.Subset.antisymm (Set.iUnion_subset fun i => (seq i).core.inside)
    intro x hx
    obtain ⟨i, hi⟩ := exists_mem_compactCovering (⟨x, hx⟩ : U)
    exact Set.mem_iUnion.mpr ⟨i + 1, interior_subset
      (hnextLarge i (seq i) (Or.inr ⟨⟨x, hx⟩, hi, rfl⟩))⟩
  have hbinterior (i : ℕ) : b.val ∈ interior (plCarrier (seq i).core.complex) := by
    cases i with
    | zero => exact hstartLarge (Or.inl C.base_mem)
    | succ i => exact hnested i (seq i).core.base_mem
  let F : SaturatedExhaustion U b := {
    core := fun i => (seq i).core
    input := fun i => (seq i).input
    steps := fun i => (seq i).steps
    input_subset := fun i => (seq i).input_subset
    trace := fun i => (seq i).trace
    saturated := fun i => (seq i).saturated
    local_bound := fun i => (seq i).local_bound
    maps := fun i => (seq i).maps
    input_nested := fun i => Set.subset_union_left.trans (hnextInput i (seq i))
    input_captures := fun i => hnextInputCapture i (seq i)
    nested := hnested
    covers := hcover
    captures := fun i => hnextCapture i (seq i)
    base_interior := hbinterior }
  exact ⟨F, Set.subset_union_left.trans hstartLarge⟩

end RauzyN4.ExteriorGeneratorExhaustion
