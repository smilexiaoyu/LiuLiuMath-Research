import RauzyN4.GeneratorCoreCertified
import RauzyN4.FrozenRelativeSurfaceGoal
import RauzyN4.PinnedLoopCompatible

section RelativeFinalUnit1

/-! Relative incompressible separators in the actual obstacle complement.
This geometric layer takes the precise Loop Theorem proposition explicitly.
The final certified entry discharges that proposition using the pinned upstream
proof. No compactification, finite presentation, no-compression premise, or
assumed injective inclusion is used in the final construction.
-/
noncomputable section
open Set Topology
open scoped Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.RelativeSurfaceGeometry
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

section CoordinateGeometry
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- The surface and its minimality are CONSTRUCTED. Its inclusion is injective
in U minus H, which is intentionally different from its inclusion into U. -/
theorem exists_relative_incompressible_separator
    (h252 : Moise252)
    (hdim : Module.finrank ℝ E = 3) (U H T : Set E)
    (hU : IsOpen U) (hH : IsCompact H) (hHc : IsConnected H)
    (hHU : H ⊆ U) (hT : IsClosed T) (hTc : IsConnected T) (hTU : T ⊆ Uᶜ) :
    ∃ (S : Geometry.SimplicialComplex ℝ E) (hSfin : S.faces.Finite),
      letI := hSfin.to_subtype
      ∃ hSV : S.space ⊆ U \ H,
        IsCombinatorialManifold 2 S ∧ IsConnected S.space ∧
        IsOrientable 2 S ∧ IsTwoSided S.space ∧ Separates S.space H T ∧
        (∀ P : Geometry.SimplicialComplex ℝ E, P.faces.Finite →
          IsCombinatorialManifold 2 P → IsConnected P.space →
          P.space ⊆ U \ H → Separates P.space H T →
          DifferentialGeometry.Homology.bettiOne S.space ≤
            DifferentialGeometry.Homology.bettiOne P.space) ∧
        ∀ x : S.space, Function.Injective (FundamentalGroup.map
          (⟨Set.inclusion hSV, continuous_inclusion hSV⟩ : C(S.space, ↥(U \ H))) x) := by
  have hHT : Disjoint H T := disjoint_left.mpr (fun x hxH hxT => hTU hxT (hHU hxH))
  obtain ⟨S,hSfin,hS,hSc,hSo,hSt,hSU,hsep,hmin⟩ :=
    exists_connected_separating_surface_bettiOne_min hdim hH hHc hT hTc hHT hU hHU
  letI : Finite S.faces := hSfin.to_subtype
  have hSV : S.space ⊆ U \ H := fun x hx =>
    ⟨hSU hx,fun hxH => hsep.left_subset_compl hxH hx⟩
  have hminV : ∀ P : Geometry.SimplicialComplex ℝ E, P.faces.Finite →
      IsCombinatorialManifold 2 P → IsConnected P.space →
      P.space ⊆ U \ H → Separates P.space H T →
      DifferentialGeometry.Homology.bettiOne S.space ≤
        DifferentialGeometry.Homology.bettiOne P.space :=
    fun P hPf hP hPc hPV hPsep => hmin P hPf hP hPc (hPV.trans sdiff_subset) hPsep
  refine ⟨S,hSfin,hSV,hS,hSc,hSo,hSt,hsep,hminV,?_⟩
  intro x
  exact hS.fundamentalGroup_map_injective_of_bettiOne_min h252
    S hdim hSc (hU.sdiff hH.isClosed) hSV hHc.isPreconnected hTc.isPreconnected
    (fun y hy hyV => hyV.2 hy) (fun y hy hyV => hTU hy hyV.1) hsep hminV x

end CoordinateGeometry

section OriginalPlane
open OrdinaryPLCore Pi1InclusionHomeomorph FiniteLoopCore

theorem separates_of_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {S H T : Set X}
    (h : Separates (e '' S) (e '' H) (e '' T)) : Separates S H T := by
  obtain ⟨A,B,hA,hB,hd,he,hH,hT⟩ := h
  refine ⟨e ⁻¹' A,e ⁻¹' B,hA.preimage e.continuous,hB.preimage e.continuous,
    hd.preimage e,?_,fun x hx => hH ⟨x,hx,rfl⟩,fun x hx => hT ⟨x,hx,rfl⟩⟩
  ext x
  change (e x ∈ A ∨ e x ∈ B) ↔ x ∉ S
  rw [← Set.mem_union,he]
  simp

structure PlaneSeparator (U H T : Set stablePlane) where
  complex : Geometry.SimplicialComplex ℝ R3Coordinates
  finite_faces : complex.faces.Finite
  surface : IsCombinatorialManifold 2 complex
  connected : IsConnected (plCarrier complex)
  compact : IsCompact (plCarrier complex)
  inside : plCarrier complex ⊆ U \ H
  separates : Separates (plCarrier complex) H T
  injective : ∀ x : ↥(plCarrier complex), Function.Injective (FundamentalGroup.map
    (⟨Set.inclusion inside, continuous_inclusion inside⟩ :
      C(↥(plCarrier complex), ↥(U \ H))) x)

/-- Coordinate geometry is transported back to the original stable plane.
The final homomorphism is literally the original inclusion. -/
theorem original_plane_separator (h252 : Moise252) (U H T : Set stablePlane)
    (hU : IsOpen U) (hH : IsCompact H) (hHc : IsConnected H) (hHU : H ⊆ U)
    (hT : IsClosed T) (hTc : IsConnected T) (hTU : T ⊆ Uᶜ) :
    Nonempty (PlaneSeparator U H T) := by
  have hTcU : stableChart '' T ⊆ (stableChart '' U)ᶜ := by
    rintro y ⟨t,ht,rfl⟩ ⟨u,hu,he⟩
    exact hTU ht (stableChart.injective he ▸ hu)
  obtain ⟨S,hSfin,hSV,hS,hSc,_,_,hsep,_,hinj⟩ :=
    exists_relative_incompressible_separator h252 (by simp [R3Coordinates])
      (stableChart '' U) (stableChart '' H) (stableChart '' T)
      (stableChart.isOpenMap U hU) (hH.image stableChart.continuous)
      (hHc.image _ stableChart.continuous.continuousOn) (Set.image_mono hHU)
      (stableChart.isClosedMap T hT) (hTc.image _ stableChart.continuous.continuousOn) hTcU
  letI : Finite S.faces := hSfin.to_subtype
  have heS : stableChart '' plCarrier S = S.space := by
    ext y
    simp [plCarrier]
  have heV : stableChart '' (U \ H) = stableChart '' U \ stableChart '' H :=
    Set.image_sdiff stableChart.injective U H
  have hinside : plCarrier S ⊆ U \ H := by
    rintro y ⟨z,hz,rfl⟩
    obtain ⟨w,hw,hwz⟩ := heV.symm.subset (hSV hz)
    simpa only [← hwz,stableChart.symm_apply_apply] using hw
  have hsep' : Separates (plCarrier S) H T := by
    apply separates_of_image stableChart
    simpa only [heS] using hsep
  have hinj' : ∀ x : ↥(plCarrier S), Function.Injective (FundamentalGroup.map
      (⟨Set.inclusion hinside, continuous_inclusion hinside⟩ :
        C(↥(plCarrier S), ↥(U \ H))) x) := by
    apply all_inclusion_pi1_injective_of_image stableChart hinside
    have transport (A B : Set R3Coordinates) (hAB : A ⊆ B)
        (hA : A = S.space) (hB : B = stableChart '' U \ stableChart '' H) :
        ∀ y : ↥A, Function.Injective (FundamentalGroup.map
          (⟨Set.inclusion hAB, continuous_inclusion hAB⟩ : C(↥A, ↥B)) y) := by
      subst A B
      exact hinj
    exact transport _ _ _ heS heV
  exact ⟨{
    complex := S
    finite_faces := hSfin
    surface := hS
    connected := hSc.image _ stableChart.symm.continuous.continuousOn
    compact := (isPolyhedron_space S).isCompact.image stableChart.symm.continuous
    inside := hinside
    separates := hsep'
    injective := hinj' }⟩

structure RelativeSystem (U : Set stablePlane) (b : ↥U) (t : stablePlane) where
  core : GeneratorCore U b
  separator : PlaneSeparator U (plCarrier core.complex) {t}

/-- Both geometric objects are constructed internally; there is no assumed
surface subgroup, compression terminality, or group section. -/
theorem exists_relative_system (h252 : Moise252) (U : Set stablePlane)
    (hU : IsOpen U) (b : ↥U) [Group.FG (FundamentalGroup ↥U b)]
    (t : stablePlane) (ht : t ∉ U) : Nonempty (RelativeSystem U b t) := by
  obtain ⟨C⟩ := exists_generator_core U hU b
  obtain ⟨S⟩ := original_plane_separator h252 U (plCarrier C.complex) {t}
    hU C.compact C.connected C.inside isClosed_singleton isConnected_singleton
    (by simpa using ht)
  exact ⟨⟨C,S⟩⟩

/-- The same actual core and separator are supported in a particular open
window. Both group maps are induced by the displayed subspace inclusions. -/
structure SupportedIn {U : Set stablePlane} {b : ↥U} {t : stablePlane}
    (R : RelativeSystem U b t) (W : Set stablePlane) : Prop where
  core_inside : plCarrier R.core.complex ⊆ W
  separator_inside : plCarrier R.separator.complex ⊆ W \ plCarrier R.core.complex
  window_inside : W ⊆ U
  generates : Function.Surjective (FundamentalGroup.map
    (⟨Set.inclusion window_inside, continuous_inclusion window_inside⟩ : C(↥W, ↥U))
      ⟨b.val,core_inside R.core.base_mem⟩)
  separator_injective : ∀ x : ↥(plCarrier R.separator.complex),
    Function.Injective (FundamentalGroup.map
      (⟨Set.inclusion separator_inside, continuous_inclusion separator_inside⟩ :
        C(↥(plCarrier R.separator.complex), ↥(W \ plCarrier R.core.complex))) x)

/-- Any intermediate window containing both objects retains full original pi1
image and the separator's relative injectivity. No assertion about the full
kernel of the window's group map is made. -/
theorem supported_in_window {U : Set stablePlane} {b : ↥U} {t : stablePlane}
    (R : RelativeSystem U b t) (W : Set stablePlane)
    (hHW : plCarrier R.core.complex ⊆ W)
    (hSW : plCarrier R.separator.complex ⊆ W) (hWU : W ⊆ U) :
    SupportedIn R W := by
  have hSW' : plCarrier R.separator.complex ⊆ W \ plCarrier R.core.complex :=
    fun x hx => ⟨hSW hx,(R.separator.inside hx).2⟩
  have hWV : W \ plCarrier R.core.complex ⊆ U \ plCarrier R.core.complex :=
    fun x hx => ⟨hWU hx.1,hx.2⟩
  refine ⟨hHW,hSW',hWU,?_,?_⟩
  · exact inclusion_pi1_surjective_of_smaller hHW hWU
      ⟨b.val,R.core.base_mem⟩ R.core.generates
  · intro x
    exact inclusion_pi1_injective_of_larger hSW' hWV x (R.separator.injective x)

/-- There is ONE stage after which EVERY later shell supports the SAME core and
separator. This is an eventual geometric statement, not a changing choice of
surface or a finite-batch relation statement. -/
theorem eventually_supported_in_exhaustion {U : Set stablePlane} {b : ↥U}
    {t : stablePlane} (R : RelativeSystem U b t)
    (E : TerminalShellExhaustion.Exhaustion U) :
    ∃ k : ℕ, ∀ j : ℕ, k ≤ j → SupportedIn R (interior (E.carrier j)) := by
  have hcompact := R.core.compact.union R.separator.compact
  have hinside : plCarrier R.core.complex ∪ plCarrier R.separator.complex ⊆ U :=
    union_subset R.core.inside (R.separator.inside.trans sdiff_subset)
  obtain ⟨k,hk⟩ := E.compact_cofinal _ hcompact hinside
  refine ⟨k,fun j hj => ?_⟩
  have hkj := interior_mono (E.monotone_carrier hj)
  apply supported_in_window R (interior (E.carrier j))
  · exact (subset_union_left.trans hk).trans hkj
  · exact (subset_union_right.trans hk).trans hkj
  · exact interior_subset.trans (E.inside j)

/-- Every actual nullhomotopy in U of an essential loop on the separator must
meet the constructed core. This gives a geometric obstruction on the original
homotopy, rather than an assertion about an abstract group kernel. -/
theorem essential_nullhomotopy_meets_core {U : Set stablePlane} {b : ↥U}
    {t : stablePlane} (R : RelativeSystem U b t)
    (x : ↥(plCarrier R.separator.complex)) (p : Path x x)
    (hp : ¬ p.Homotopic (Path.refl x))
    (F : Path.Homotopy
      (p.map (continuous_inclusion (R.separator.inside.trans sdiff_subset)))
      ((Path.refl x).map (continuous_inclusion
        (R.separator.inside.trans sdiff_subset)))) :
    ∃ z : unitInterval × unitInterval, (F z).val ∈ plCarrier R.core.complex := by
  classical
  by_contra hn
  push Not at hn
  let fV : C(↥(plCarrier R.separator.complex), ↥(U \ plCarrier R.core.complex)) :=
    ⟨Set.inclusion R.separator.inside,continuous_inclusion R.separator.inside⟩
  have lifted : (p.map fV.continuous).Homotopic
      ((Path.refl x).map fV.continuous) := by
    exact ⟨{
      toFun := fun z => ⟨(F z).val,⟨(F z).property,hn z⟩⟩
      continuous_toFun := (continuous_subtype_val.comp F.continuous).subtype_mk _
      map_zero_left := fun s => Subtype.ext
        (congrArg (fun z : ↥U => z.val) (F.map_zero_left s))
      map_one_left := fun s => Subtype.ext
        (congrArg (fun z : ↥U => z.val) (F.map_one_left s))
      prop' := fun r s hs => Subtype.ext
        (congrArg (fun z : ↥U => z.val) (F.eq_fst r hs)) }⟩
  apply hp
  apply Path.Homotopic.Quotient.eq.mp
  apply R.separator.injective x
  exact Path.Homotopic.Quotient.eq.mpr lifted

open GlobalPairEmbedding GlobalSafeRemainder GlobalLocalCapture

/-- The construction consumes the original n4 boundary capture theorem on BOTH
sides at EVERY point and EVERY requested positive scale. The boundary point
itself is the separated external point. The Loop Theorem premise is discharged
by the certified entry, rather than left as a new hypothesis on n4. -/
theorem original_both_sides_relative_system
    (h252 : Moise252)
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
        ∃ (E : TerminalShellExhaustion.Exhaustion
            (pathComponentIn (interior (carrier A)) a))
          (R : RelativeSystem (pathComponentIn (interior (carrier A)) a)
            ⟨a,mem_pathComponentIn_self ha⟩ p),
          ∃ k : ℕ, ∀ j : ℕ, k ≤ j → SupportedIn R (interior (E.carrier j)) := by
  obtain ⟨q,A,a,δ,hδ,hA,ha,hcap,hsmall,⟨E⟩⟩ :=
    TerminalShellExhaustion.original_both_sides_shell_exhaustion
      central hc inside p hp ε hε
  let U : Set stablePlane := pathComponentIn (interior (carrier A)) a
  let b : ↥U := ⟨a,mem_pathComponentIn_self ha⟩
  letI : Group.FG (FundamentalGroup ↥U b) := actual_component_fg q A hA a b
  have hpout : p ∉ side central inside := by
    cases inside with
    | false =>
      change p ∉ (planeTranslate central)ᶜ
      exact fun h => h ((planeTranslate_isClosed central).frontier_subset hp)
    | true =>
      change p ∉ interior (planeTranslate central)
      exact hp.2
  have hpU : p ∉ U := fun h => hpout (hsmall h).1
  obtain ⟨R⟩ := exists_relative_system h252 U
    (GlobalFiniteComponents.global_open_component_isOpen A a) b p hpU
  exact ⟨q,A,a,δ,hδ,hA,ha,hcap,hsmall,E,R,eventually_supported_in_exhaustion R E⟩

end OriginalPlane
end RauzyN4.RelativeSurfaceGeometry

#print axioms RauzyN4.RelativeSurfaceGeometry.original_plane_separator
#print axioms RauzyN4.RelativeSurfaceGeometry.eventually_supported_in_exhaustion
#print axioms RauzyN4.RelativeSurfaceGeometry.essential_nullhomotopy_meets_core
#print axioms RauzyN4.RelativeSurfaceGeometry.original_both_sides_relative_system

end
end RelativeFinalUnit1

section RelativeFinalUnit2

/-! Certified actual relative incompressible surfaces for n4.

The standalone PinnedLoopCertified producer rechecks the frozen upstream proof
of `moise252`. PinnedLoopCompatible then rechecks its proof terms against the
original n4 parent declarations through Lean's official kernel replay API.
The standalone producer object is read as metadata and is not imported into
the original-parent environment. No upstream source or fixed dependency is
modified, and no vendor-module equivalence is claimed. The original n4 consumer
has no Loop Theorem, no-compression, finite-presentation, compactification,
injective-map, or geometric-core hypothesis.

The proven inclusion is S -> U minus H. It is not S -> U. The core H maps
surjectively to pi1(U); a Scott-core isomorphism and terminal completion remain
separate obligations.
-/

noncomputable section
open Set Topology
open scoped Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.RelativeSurfaceCore

open OrdinaryPLCore RelativeSurfaceGeometry
open GlobalPairEmbedding GlobalSafeRemainder GlobalLocalCapture

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

/-- Exact proof reused from the fixed upstream producer, with no new premise. -/
theorem pinned_loop_theorem : Moise252 :=
  PinnedLoopCompatible.loop_theorem

/-- A finite connected ordinary PL generating core and a relative incompressible
separator are constructed from the original open subset and its actual pi1. -/
theorem actual_relative_system (U : Set stablePlane) (hU : IsOpen U)
    (b : ↥U) [Group.FG (FundamentalGroup ↥U b)]
    (t : stablePlane) (ht : t ∉ U) : Nonempty (RelativeSystem U b t) :=
  exists_relative_system pinned_loop_theorem U hU b t ht

/-- Unconditional original-object consumer: every original boundary point, both
original sides, and every positive requested radius. One fixed core and one
fixed relative incompressible surface work in every sufficiently late shell. -/
theorem original_both_sides_relative_surface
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
        ∃ (E : TerminalShellExhaustion.Exhaustion
            (pathComponentIn (interior (carrier A)) a))
          (R : RelativeSystem (pathComponentIn (interior (carrier A)) a)
            ⟨a,mem_pathComponentIn_self ha⟩ p),
          ∃ k : ℕ, ∀ j : ℕ, k ≤ j → SupportedIn R (interior (E.carrier j)) :=
  original_both_sides_relative_system pinned_loop_theorem
    central hc inside p hp ε hε

/-- The independently precompiled goal exposes all original sets and all
actual inclusion maps, without relying on the new geometric wrappers. -/
theorem original_frozen_goal : FrozenRelativeSurfaceGoal := by
  intro central hc inside p hp ε hε
  obtain ⟨q,A,a,δ,hδ,hA,ha,hcap,hsmall,E,R,k,hk⟩ :=
    original_both_sides_relative_surface central hc inside p hp ε hε
  refine ⟨q,A,a,δ,hδ,hA,ha,hcap,hsmall,
    R.core.complex,R.separator.complex,
    R.core.finite_faces,R.core.manifold,R.core.compact,R.core.connected,
    R.separator.finite_faces,R.separator.surface,R.separator.compact,R.separator.connected,
    R.core.inside,R.core.base_mem,R.separator.inside,
    R.core.generates,R.separator.separates,R.separator.injective,E,k,?_⟩
  intro j hj
  have h := hk j hj
  exact ⟨h.core_inside,h.separator_inside,h.window_inside,h.generates,h.separator_injective⟩

end RauzyN4.RelativeSurfaceCore

#print axioms RauzyN4.RelativeSurfaceCore.pinned_loop_theorem
#print axioms RauzyN4.RelativeSurfaceCore.actual_relative_system
#print axioms RauzyN4.RelativeSurfaceCore.original_both_sides_relative_surface
#print axioms RauzyN4.RelativeSurfaceCore.original_frozen_goal

set_option Elab.async false
set_option maxHeartbeats 0
open Lean Elab Command in
run_cmd do
  let targets : List Name := [
    `RauzyN4.Pi1InclusionHomeomorph.all_inclusion_pi1_injective_of_image,
    `RauzyN4.Pi1InclusionHomeomorph.inclusion_pi1_injective_of_larger,
    `RauzyN4.Pi1InclusionHomeomorph.inclusion_pi1_surjective_of_smaller,
    `RauzyN4.RelativeSurfaceGeometry.connected_compact_PL_neighborhood,
    `RauzyN4.RelativeSurfaceGeometry.original_connected_PL_neighborhood,
    `RauzyN4.RelativeSurfaceGeometry.exists_generator_core,
    `RauzyN4.RelativeSurfaceGeometry.actual_component_fg,
    `RauzyN4.RelativeSurfaceGeometry.original_both_sides_generator_core,
    `RauzyN4.RelativeSurfaceGeometry.exists_relative_incompressible_separator,
    `RauzyN4.RelativeSurfaceGeometry.original_plane_separator,
    `RauzyN4.RelativeSurfaceGeometry.exists_relative_system,
    `RauzyN4.RelativeSurfaceGeometry.supported_in_window,
    `RauzyN4.RelativeSurfaceGeometry.eventually_supported_in_exhaustion,
    `RauzyN4.RelativeSurfaceGeometry.essential_nullhomotopy_meets_core,
    `RauzyN4.RelativeSurfaceGeometry.original_both_sides_relative_system,
    `RauzyN4.RelativeSurfaceCore.pinned_loop_theorem,
    `RauzyN4.RelativeSurfaceCore.actual_relative_system,
    `RauzyN4.RelativeSurfaceCore.original_both_sides_relative_surface,
    `RauzyN4.RelativeSurfaceCore.original_frozen_goal]
  let env ← getEnv
  for target in targets do
    let some ci := env.find? target | throwError "MISSING_RELATIVE_SURFACE_TARGET {target}"
    unless ci.isTheorem do throwError "RELATIVE_SURFACE_TARGET_NOT_THEOREM {target}"
    if ci.isUnsafe || ci.isPartial then throwError "UNSAFE_RELATIVE_SURFACE_TARGET {target}"
    let axs ← Lean.collectAxioms target
    for ax in axs do
      unless ax == `propext || ax == `Classical.choice || ax == `Quot.sound do
        throwError "UNPAID_RELATIVE_SURFACE_AXIOM {target}: {ax}"
    logInfo m!"RELATIVE_SURFACE_TARGET_ACCEPTED {target} :: {axs.toList}"
  logInfo m!"RELATIVE_SURFACE_TARGET_TOTAL {targets.length}"

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (name,info) in Lean.SMap.foldStage2 (fun acc n i => (n,i)::acc)
      ([] : List (Name × ConstantInfo)) env.constants do
    if "RauzyN4.RelativeSurfaceCore.".isPrefixOf name.toString then
      if info.isUnsafe || info.isPartial then
        throwError "UNSAFE_PARTIAL_RELATIVE_SURFACE_MATH {name}"
      count := count + 1
  logInfo m!"RELATIVE_SURFACE_CURRENT_DECLARATIONS {count}"
  logInfo "RELATIVE_SURFACE_UNSAFE_PARTIAL_MATH 0"

#check RauzyN4.RelativeSurfaceCore.original_both_sides_relative_surface

end
end RelativeFinalUnit2
