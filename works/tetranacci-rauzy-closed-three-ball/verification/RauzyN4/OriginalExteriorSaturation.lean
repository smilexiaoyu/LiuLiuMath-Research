import RauzyN4.ExteriorSaturationCertified

/-! Exterior saturation for the actual n4 generator core.

The initial coordinate complex is exactly the accepted generator complex.
The terminal carrier is obtained by its actual exterior trace, and the map
back to the original captured U is the literal inclusion of its plCarrier.
Every original basepoint is retained by carrier inclusion. The kernels in
the map formulas are the kernels of these core-to-U inclusions; no identity
with SameKernelCommutatorGoal.localKernel is asserted.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalExteriorSaturation

open RelativeSurfaceGeometry OrdinaryPLCore GeneratorCoreAmbientBridge
open ExteriorSaturationGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {U : Set stablePlane} {b : U}

/-- The accepted generator is used unchanged as the initial coordinate core. -/
def coordinateCore (C : GeneratorCore U b) : CoreIn (stableChart '' U) where
  complex := C.complex
  finite_faces := C.finite_faces
  manifold := C.manifold
  connected := coordinate_connected C
  inside := coordinateInside C

@[simp] theorem coordinateCore_complex (C : GeneratorCore U b) :
    (coordinateCore C).complex = C.complex := rfl

/-- A coordinate core in the actual chart gives its literal original carrier
inside the original U, using the same fixed chart inverse. -/
def originalInside (R : CoreIn (stableChart '' U)) : plCarrier R.complex ⊆ U := by
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨z, hz, he⟩ := R.inside hy
  simpa only [← he, stableChart.symm_apply_apply] using hz

/-- Enlargement is transported as inclusion of the actual original subsets. -/
def originalSubset (C : GeneratorCore U b) (R : CoreIn (stableChart '' U))
    (hCR : C.complex.space ⊆ R.carrier) :
    plCarrier C.complex ⊆ plCarrier R.complex :=
  Set.image_mono hCR

/-- The original generator anchor survives every exterior enlargement. -/
def originalBase (C : GeneratorCore U b) (R : CoreIn (stableChart '' U))
    (hCR : C.complex.space ⊆ R.carrier) : plCarrier R.complex :=
  ⟨b.val, originalSubset C R hCR C.base_mem⟩

/-- The exact commuting triangle in the original U, at any original source
point. Its maps are literal inclusions, with no abstract group replacement. -/
theorem original_inclusion_comp (C : GeneratorCore U b)
    (R : CoreIn (stableChart '' U)) (hCR : C.complex.space ⊆ R.carrier)
    (x : plCarrier C.complex) :
    (FundamentalGroup.map (ContinuousMap.inclusion (originalInside R))
      (Set.inclusion (originalSubset C R hCR) x)).comp
      (FundamentalGroup.map (ContinuousMap.inclusion (originalSubset C R hCR)) x) =
    FundamentalGroup.map (ContinuousMap.inclusion C.inside) x := by
  ext g
  induction g using Path.Homotopic.Quotient.ind with
  | mk p => rfl

/-- Surjectivity of the actual coordinate inclusion transfers through the
same ambient homeomorphism to the literal original-carrier inclusion. -/
theorem original_quotient_surjective (C : GeneratorCore U b)
    (R : CoreIn (stableChart '' U)) (hCR : C.complex.space ⊆ R.carrier)
    (hq : ∀ y : C.complex.space,
      Function.Surjective (FundamentalGroup.map (ContinuousMap.inclusion hCR) y))
    (x : plCarrier C.complex) :
    Function.Surjective (FundamentalGroup.map
      (ContinuousMap.inclusion (originalSubset C R hCR)) x) := by
  obtain ⟨y, hy, hyx⟩ := x.property
  let y₀ : C.complex.space := ⟨y, hy⟩
  have h := inclusion_pi1_surjective_image stableChart.symm hCR y₀ (hq y₀)
  have hbase : (stableChart.symm.image C.complex.space) y₀ = x := by
    apply Subtype.ext
    exact hyx
  rw [hbase] at h
  exact h

/-- The original core-to-U kernel is retained by its exact image under the
actual quotient. This predicate makes no assertion about localKernel. -/
def OriginalMapInvariants (C : GeneratorCore U b)
    (R : CoreIn (stableChart '' U)) (hCR : C.complex.space ⊆ R.carrier) : Prop :=
  ∀ x : plCarrier C.complex,
    let q := FundamentalGroup.map (ContinuousMap.inclusion (originalSubset C R hCR)) x
    let α := FundamentalGroup.map (ContinuousMap.inclusion C.inside) x
    let β := FundamentalGroup.map (ContinuousMap.inclusion (originalInside R))
      (Set.inclusion (originalSubset C R hCR) x)
    Function.Surjective q ∧ β.comp q = α ∧
      β.range = α.range ∧ β.ker = α.ker.map q ∧
      (Group.IsPerfect α.ker → Group.IsPerfect β.ker)

theorem original_maps_of_coordinate_surjective (C : GeneratorCore U b)
    (R : CoreIn (stableChart '' U)) (hCR : C.complex.space ⊆ R.carrier)
    (hq : ∀ y : C.complex.space,
      Function.Surjective (FundamentalGroup.map (ContinuousMap.inclusion hCR) y)) :
    OriginalMapInvariants C R hCR := by
  intro x
  let q := FundamentalGroup.map (ContinuousMap.inclusion (originalSubset C R hCR)) x
  let α := FundamentalGroup.map (ContinuousMap.inclusion C.inside) x
  let β := FundamentalGroup.map (ContinuousMap.inclusion (originalInside R))
    (Set.inclusion (originalSubset C R hCR) x)
  have hqs : Function.Surjective q := original_quotient_surjective C R hCR hq x
  have hcomp : β.comp q = α := original_inclusion_comp C R hCR x
  exact ⟨hqs, hcomp,
    ExteriorQuotientKernelTrace.range_eq_of_surjective_square q α β hqs hcomp,
    ExteriorQuotientKernelTrace.ker_eq_image_of_surjective_square q α β hqs hcomp,
    ExteriorQuotientKernelTrace.isPerfect_kernel_of_surjective_square q α β hqs hcomp⟩

/-- Full generation of the original U is inherited from the accepted original
generator, at its unchanged anchor. No final-generation premise is added. -/
theorem original_final_generates (C : GeneratorCore U b)
    (R : CoreIn (stableChart '' U)) (hCR : C.complex.space ⊆ R.carrier) :
    Function.Surjective (FundamentalGroup.map
      (ContinuousMap.inclusion (originalInside R)) (originalBase C R hCR)) := by
  let x : plCarrier C.complex := ⟨b.val, C.base_mem⟩
  let q := FundamentalGroup.map (ContinuousMap.inclusion (originalSubset C R hCR)) x
  let β := FundamentalGroup.map (ContinuousMap.inclusion (originalInside R))
    (Set.inclusion (originalSubset C R hCR) x)
  change Function.Surjective β
  apply ExteriorHandleAmbientMaps.surjective_second_of_surjective_comp q β
  rw [original_inclusion_comp C R hCR x]
  exact C.generates

/-- The final geometric carrier itself is another generator core for the
same original U and the same original b; its complex is exactly R.complex. -/
def enlargedGeneratorCore (C : GeneratorCore U b)
    (R : CoreIn (stableChart '' U)) (hCR : C.complex.space ⊆ R.carrier) :
    GeneratorCore U b where
  complex := R.complex
  finite_faces := R.finite_faces
  manifold := R.manifold
  compact := (isPolyhedron_space R.complex).isCompact.image stableChart.symm.continuous
  connected := R.connected.image stableChart.symm stableChart.symm.continuous.continuousOn
  inside := originalInside R
  base_mem := originalSubset C R hCR C.base_mem
  generates := original_final_generates C R hCR

@[simp] theorem enlargedGeneratorCore_complex (C : GeneratorCore U b)
    (R : CoreIn (stableChart '' U)) (hCR : C.complex.space ⊆ R.carrier) :
    (enlargedGeneratorCore C R hCR).complex = R.complex := rfl

/-- A finite saturated exterior trace is constructed from the actual original
generator alone. The geometry is selected before all original source points,
and all map formulas have the original captured U as target. -/
theorem actual_generator_core_saturation (C : GeneratorCore U b) (hU : IsOpen U) :
    ∃ (n : ℕ) (R : CoreIn (stableChart '' U))
      (hCR : C.complex.space ⊆ R.carrier),
      ActualExteriorTrace (coordinateCore C) R n ∧ ExteriorSaturated R ∧
      n + cost R ≤ cost (coordinateCore C) ∧ OriginalMapInvariants C R hCR ∧
      Function.Surjective (FundamentalGroup.map
        (ContinuousMap.inclusion (originalInside R)) (originalBase C R hCR)) := by
  obtain ⟨n, R, hCR, htrace, hterminal, hbound, hmaps⟩ :=
    ExteriorSaturationCertified.actual_exterior_saturation
      (E := R3Coordinates) (stableChart '' U) (stableChart.isOpenMap U hU)
      (by simp [R3Coordinates]) (coordinateCore C)
  have hq : ∀ y : C.complex.space,
      Function.Surjective (FundamentalGroup.map (ContinuousMap.inclusion hCR) y) :=
    fun y => (hmaps y).1
  exact ⟨n, R, hCR, htrace, hterminal, hbound,
    original_maps_of_coordinate_surjective C R hCR hq,
    original_final_generates C R hCR⟩

open GlobalPairEmbedding GlobalSafeRemainder GlobalLocalCapture

/-- Every original boundary point, either original side, and every positive
requested radius retain their actual captured open component and produce an
exterior-saturated generator there, with a finite actual trace and its bound. -/
theorem original_both_sides_exterior_saturation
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
        let U : Set stablePlane := pathComponentIn (interior (carrier A)) a
        ∃ (C : GeneratorCore U ⟨a, mem_pathComponentIn_self ha⟩)
          (n : ℕ) (R : CoreIn (stableChart '' U))
          (hCR : C.complex.space ⊆ R.carrier),
          ActualExteriorTrace (coordinateCore C) R n ∧ ExteriorSaturated R ∧
          n + cost R ≤ cost (coordinateCore C) ∧ OriginalMapInvariants C R hCR ∧
          Function.Surjective (FundamentalGroup.map
            (ContinuousMap.inclusion (originalInside R)) (originalBase C R hCR)) := by
  obtain ⟨q, A, a, δ, hδ, hA, ha, hcapture, hsmall, ⟨C⟩⟩ :=
    RelativeSurfaceGeometry.original_both_sides_generator_core
      central hc inside p hp ε hε
  obtain ⟨n, R, hCR, htrace, hterminal, hbound, hmaps, hgen⟩ :=
    actual_generator_core_saturation C
      (GlobalFiniteComponents.global_open_component_isOpen A a)
  exact ⟨q, A, a, δ, hδ, hA, ha, hcapture, hsmall,
    C, n, R, hCR, htrace, hterminal, hbound, hmaps, hgen⟩

end RauzyN4.OriginalExteriorSaturation
