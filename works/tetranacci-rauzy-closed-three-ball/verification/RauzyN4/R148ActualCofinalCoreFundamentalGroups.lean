import RauzyN4.R148ActualCofinalStoppingCores
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-! Actual loop and fundamental-group localization in the whole stopping cores.

UNVERIFIED author candidate: no Lean/compiler command has been run by the author.

The open ambient set is literally the original tile interior.  Each core
open set is literally the interior of the complete stopping core.  An
actual path's entire compact image is placed in all sufficiently late
core interiors by the proved positive-buffer theorem.  Its restriction
preserves EVERY parameter value, with the original based inclusion map.
The layer can depend on the loop/class; no fixed-layer surjectivity or
finite generation is asserted. -/

noncomputable section
open Set Topology
open scoped ContinuousMap

namespace RauzyN4.R148ActualCofinalCoreFundamentalGroups
open R148ActualCofinalStoppingCores

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

/-- The literal actual original open interior, as a space. -/
abbrev OriginalInside := ↥(interior (planeTranslate 0))

/-- The literal open interior of the entire retained stopping core. -/
abbrev CoreInside (q : ℕ) := ↥(interior (stoppingCore q))

theorem core_inside_subset_original (q : ℕ) :
    interior (stoppingCore q) ⊆ interior (planeTranslate 0) :=
  interior_subset.trans (stoppingCore_subset_inside q)

/-- The original value-preserving inclusion, without a replacement model. -/
def coreInclusion (q : ℕ) : C(CoreInside q, OriginalInside) :=
  ContinuousMap.inclusion (core_inside_subset_original q)

@[simp] theorem coreInclusion_val (q : ℕ) (z : CoreInside q) :
    (coreInclusion q z : stablePlane) = (z : stablePlane) := rfl

/-- The same actual ambient point, carrying its genuine core membership. -/
def coreBasepoint (q : ℕ) (x : OriginalInside)
    (hx : (x : stablePlane) ∈ interior (stoppingCore q)) : CoreInside q :=
  ⟨(x : stablePlane), hx⟩

theorem coreInclusion_basepoint (q : ℕ) (x : OriginalInside)
    (hx : (x : stablePlane) ∈ interior (stoppingCore q)) :
    coreInclusion q (coreBasepoint q x hx) = x :=
  Subtype.ext rfl

/-- The entire parameter image, in the actual original stable plane. -/
def insidePathCarrier {x y : OriginalInside} (η : Path x y) : Set stablePlane :=
  Set.range (fun t : unitInterval => (η t : stablePlane))

theorem insidePathCarrier_isCompact {x y : OriginalInside} (η : Path x y) :
    IsCompact (insidePathCarrier η) :=
  isCompact_range (continuous_subtype_val.comp η.continuous)

theorem insidePathCarrier_subset_inside {x y : OriginalInside} (η : Path x y) :
    insidePathCarrier η ⊆ interior (planeTranslate 0) := by
  rintro z ⟨t, rfl⟩
  exact (η t).property

/-- This invokes ACTUAL positive-buffer cofinality on the whole compact
path image; no cofinality certificate is a caller input. -/
theorem path_eventually_inside_core {x y : OriginalInside} (η : Path x y) :
    ∃ N : ℕ, ∀ q : ℕ, N ≤ q →
      ∀ t : unitInterval, (η t : stablePlane) ∈ interior (stoppingCore q) := by
  obtain ⟨δ, _hδ, N, hN⟩ := compact_positive_buffer_cofinal
    (insidePathCarrier η) (insidePathCarrier_isCompact η)
    (insidePathCarrier_subset_inside η)
  refine ⟨N, ?_⟩
  intro q hq t
  exact (hN q hq).1
    (Metric.self_subset_cthickening (δ := δ) (insidePathCarrier η) ⟨t, rfl⟩)

/-- Restrict the SAME path into a literal core open set. -/
def corePath (q : ℕ) {x y : OriginalInside}
    (hx : (x : stablePlane) ∈ interior (stoppingCore q))
    (hy : (y : stablePlane) ∈ interior (stoppingCore q))
    (η : Path x y)
    (hη : ∀ t : unitInterval, (η t : stablePlane) ∈ interior (stoppingCore q)) :
    Path (coreBasepoint q x hx) (coreBasepoint q y hy) where
  toFun := fun t => ⟨(η t : stablePlane), hη t⟩
  continuous_toFun := (continuous_subtype_val.comp η.continuous).subtype_mk hη
  source' := Subtype.ext (congrArg (fun z : OriginalInside => (z : stablePlane)) η.source)
  target' := Subtype.ext (congrArg (fun z : OriginalInside => (z : stablePlane)) η.target)

/-- Projection is literal equality at EVERY unit-interval parameter. -/
theorem corePath_project (q : ℕ) {x y : OriginalInside}
    (hx : (x : stablePlane) ∈ interior (stoppingCore q))
    (hy : (y : stablePlane) ∈ interior (stoppingCore q))
    (η : Path x y)
    (hη : ∀ t : unitInterval, (η t : stablePlane) ∈ interior (stoppingCore q))
    (t : unitInterval) :
    coreInclusion q (corePath q hx hy η hη t) = η t :=
  Subtype.ext rfl

/-- Equality of complete based paths, with the genuine endpoint casts. -/
theorem corePath_project_eq (q : ℕ) {x y : OriginalInside}
    (hx : (x : stablePlane) ∈ interior (stoppingCore q))
    (hy : (y : stablePlane) ∈ interior (stoppingCore q))
    (η : Path x y)
    (hη : ∀ t : unitInterval, (η t : stablePlane) ∈ interior (stoppingCore q)) :
    ((corePath q hx hy η hη).map (coreInclusion q).continuous).cast
      (coreInclusion_basepoint q x hx).symm
      (coreInclusion_basepoint q y hy).symm = η := by
  apply Path.ext
  funext t
  exact corePath_project q hx hy η hη t

/-- A loop admits value-identical restrictions in ALL sufficiently late
core interiors, with precisely its original basepoint. -/
theorem loop_in_all_later_cores (x : OriginalInside) (η : Path x x) :
    ∃ N : ℕ, ∀ q : ℕ, N ≤ q →
      ∃ hx : (x : stablePlane) ∈ interior (stoppingCore q),
      ∃ ηq : Path (coreBasepoint q x hx) (coreBasepoint q x hx),
        ∀ t : unitInterval, coreInclusion q (ηq t) = η t := by
  obtain ⟨N, hN⟩ := path_eventually_inside_core η
  refine ⟨N, ?_⟩
  intro q hq
  have hx : (x : stablePlane) ∈ interior (stoppingCore q) := by
    simpa only [η.source] using hN q hq 0
  exact ⟨hx, corePath q hx hx η (hN q hq),
    corePath_project q hx hx η (hN q hq)⟩

theorem exists_actual_loop_in_core (x : OriginalInside) (η : Path x x) :
    ∃ q : ℕ, ∃ hx : (x : stablePlane) ∈ interior (stoppingCore q),
      ∃ ηq : Path (coreBasepoint q x hx) (coreBasepoint q x hx),
        ∀ t : unitInterval, coreInclusion q (ηq t) = η t := by
  obtain ⟨N, hN⟩ := loop_in_all_later_cores x η
  obtain ⟨hx, ηq, hvalues⟩ := hN N le_rfl
  exact ⟨N, hx, ηq, hvalues⟩

/-- The SAME inclusion-induced based fundamental-group homomorphism. -/
def coreFundamentalGroupMap (q : ℕ) (x : OriginalInside)
    (hx : (x : stablePlane) ∈ interior (stoppingCore q)) :
    FundamentalGroup (CoreInside q) (coreBasepoint q x hx) →*
      FundamentalGroup OriginalInside x :=
  FundamentalGroup.mapOfEq (coreInclusion q) (coreInclusion_basepoint q x hx)

theorem coreFundamentalGroupMap_mk_of_projection (q : ℕ) (x : OriginalInside)
    (hx : (x : stablePlane) ∈ interior (stoppingCore q))
    (ηq : Path (coreBasepoint q x hx) (coreBasepoint q x hx)) (η : Path x x)
    (hvalues : ∀ t : unitInterval, coreInclusion q (ηq t) = η t) :
    coreFundamentalGroupMap q x hx (Path.Homotopic.Quotient.mk ηq) =
      Path.Homotopic.Quotient.mk η := by
  unfold coreFundamentalGroupMap
  rw [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast]
  apply congrArg (fun p : Path x x => Path.Homotopic.Quotient.mk p)
  apply Path.ext
  funext t
  exact hvalues t

/-- Every actual ambient class comes from some actual core by the original
`mapOfEq`.  The layer may depend on the class; there is no fixed-layer
surjectivity hypothesis or conclusion. -/
theorem fundamentalGroup_element_from_actual_core (x : OriginalInside)
    (g : FundamentalGroup OriginalInside x) :
    ∃ q : ℕ, ∃ hx : (x : stablePlane) ∈ interior (stoppingCore q),
      ∃ gq : FundamentalGroup (CoreInside q) (coreBasepoint q x hx),
        FundamentalGroup.mapOfEq (coreInclusion q)
          (coreInclusion_basepoint q x hx) gq = g := by
  obtain ⟨η, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  obtain ⟨q, hx, ηq, hvalues⟩ := exists_actual_loop_in_core x η
  exact ⟨q, hx, Path.Homotopic.Quotient.mk ηq,
    coreFundamentalGroupMap_mk_of_projection q x hx ηq η hvalues⟩

/-! Literal two-level inclusion and based-map compatibility. -/

/-- The actual core inclusion supplied by the proved stopping monotonicity. -/
def coreLevelInclusion {q r : ℕ} (hqr : q ≤ r) : C(CoreInside q, CoreInside r) :=
  ContinuousMap.inclusion (stoppingCore_interior_monotone hqr)

@[simp] theorem coreLevelInclusion_val {q r : ℕ} (hqr : q ≤ r) (z : CoreInside q) :
    (coreLevelInclusion hqr z : stablePlane) = (z : stablePlane) := rfl

theorem coreLevelInclusion_basepoint {q r : ℕ} (hqr : q ≤ r) (x : OriginalInside)
    (hx : (x : stablePlane) ∈ interior (stoppingCore q)) :
    coreLevelInclusion hqr (coreBasepoint q x hx) =
      coreBasepoint r x (stoppingCore_interior_monotone hqr hx) :=
  Subtype.ext rfl

theorem coreInclusion_comp_coreLevelInclusion {q r : ℕ} (hqr : q ≤ r) :
    (coreInclusion r).comp (coreLevelInclusion hqr) = coreInclusion q := by
  apply ContinuousMap.ext
  intro z
  exact Subtype.ext rfl

def coreLevelFundamentalGroupMap {q r : ℕ} (hqr : q ≤ r) (x : OriginalInside)
    (hx : (x : stablePlane) ∈ interior (stoppingCore q)) :
    FundamentalGroup (CoreInside q) (coreBasepoint q x hx) →*
      FundamentalGroup (CoreInside r)
        (coreBasepoint r x (stoppingCore_interior_monotone hqr hx)) :=
  FundamentalGroup.mapOfEq (coreLevelInclusion hqr)
    (coreLevelInclusion_basepoint hqr x hx)

private theorem based_group_map_comp {X Y Z : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {x : X} {y : Y} {z : Z} (f : C(X, Y)) (g : C(Y, Z))
    (hf : f x = y) (hg : g y = z) :
    (FundamentalGroup.mapOfEq g hg).comp (FundamentalGroup.mapOfEq f hf) =
      FundamentalGroup.mapOfEq (g.comp f) ((congrArg g hf).trans hg) := by
  subst y
  subst z
  ext p
  simp only [MonoidHom.comp_apply, FundamentalGroup.mapOfEq_apply,
    Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.map_comp]

private theorem based_group_map_congr {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
    (f g : C(X, Y)) (hf : f x = y) (hg : g x = y) (hfg : f = g) :
    FundamentalGroup.mapOfEq f hf = FundamentalGroup.mapOfEq g hg := by
  subst g
  rfl

/-- The original based maps commute, with the genuine same-point casts. -/
theorem coreFundamentalGroupMap_compatibility {q r : ℕ} (hqr : q ≤ r)
    (x : OriginalInside) (hx : (x : stablePlane) ∈ interior (stoppingCore q)) :
    (coreFundamentalGroupMap r x (stoppingCore_interior_monotone hqr hx)).comp
        (coreLevelFundamentalGroupMap hqr x hx) =
      coreFundamentalGroupMap q x hx := by
  unfold coreFundamentalGroupMap coreLevelFundamentalGroupMap
  rw [based_group_map_comp]
  exact based_group_map_congr _ _ _ _ (coreInclusion_comp_coreLevelInclusion hqr)

end RauzyN4.R148ActualCofinalCoreFundamentalGroups
