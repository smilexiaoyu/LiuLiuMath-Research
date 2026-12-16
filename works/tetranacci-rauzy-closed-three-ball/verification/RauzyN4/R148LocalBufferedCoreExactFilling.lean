import RauzyN4.ControlledCircleFilling
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.MetricSpace.Thickening

/-!
Actual open-side filling interface, kept independent of the still missing
geometric zero-map certificate.

This file is an UNVERIFIED staging candidate.  It proves the small
functional bridge needed after the geometry is supplied:

* a radius `δ` is fixed in the data before a circle is chosen;
* compact, increasing source cores are buffered inside one open side and
  cofinal for compact subsets of that `δ`-ball;
* increasing target buffers lie in the same open side and in the prescribed
  `ε`-ball;
* a literal inclusion `K q ⊆ L r` whose based `mapOfEq` on π₁ is zero gives
  an actual closed-disk map with the original whole circle as its boundary.

No source or target simple-connectivity instance is introduced.  In
particular, the `mapOfEq` zero field remains a genuine future geometric
certificate; it is not inferred from counts, H₁, a closed-side filling, or a
collar.
-/

noncomputable section
open Set Topology
open scoped ContinuousMap

namespace RauzyN4.R148LocalBufferedCoreExactFilling

open DifferentialGeometry.Topology

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

/-! ## The literal based inclusion map and its zero certificate -/

/-- The actual based fundamental-group map of a literal subtype inclusion.
The equality used by `mapOfEq` is the subtype equality at the same ambient
point; no untyped replacement of the basepoint is used. -/
def basedInclusionMap {X : Type*} [TopologicalSpace X]
    {K L : Set X} (hKL : K ⊆ L) (x : X)
    (hxK : x ∈ K) (hxL : x ∈ L) :
    FundamentalGroup K (⟨x, hxK⟩ : K) →*
      FundamentalGroup L (⟨x, hxL⟩ : L) :=
  FundamentalGroup.mapOfEq (ContinuousMap.inclusion hKL) (Subtype.ext rfl)

/-- “The inclusion is zero” means zero on the actual integral-free vendor
fundamental group, at every actual common point.  The coefficient is the
native `FundamentalGroup`, not a homology or path-count surrogate. -/
def BasedInclusionMapZero {X : Type*} [TopologicalSpace X]
    {K L : Set X} (hKL : K ⊆ L) : Prop :=
  ∀ (x : X) (hxK : x ∈ K) (hxL : x ∈ L)
    (g : FundamentalGroup K (⟨x, hxK⟩ : K)),
    basedInclusionMap hKL x hxK hxL g = 1

/-! A zero map gives a path homotopy in the target.  This is the only group
to-path conversion used below. -/

theorem based_inclusion_zero_path_homotopic
    {X : Type*} [TopologicalSpace X]
    {K L : Set X} (hKL : K ⊆ L)
    (x : X) (hxK : x ∈ K) (hxL : x ∈ L)
    (hzero : BasedInclusionMapZero hKL)
    (p : Path (⟨x, hxK⟩ : K) (⟨x, hxK⟩ : K)) :
    ((p.map (ContinuousMap.inclusion hKL).continuous).cast
      (Subtype.ext rfl) (Subtype.ext rfl)).Homotopic
      (Path.refl (⟨x, hxL⟩ : L)) := by
  have hg := hzero x hxK hxL (Path.Homotopic.Quotient.mk p)
  change FundamentalGroup.mapOfEq (ContinuousMap.inclusion hKL)
      (Subtype.ext rfl) (Path.Homotopic.Quotient.mk p) = 1 at hg
  rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.one_def,
    ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast] at hg
  exact Path.Homotopic.Quotient.exact hg

/-! ## Fixed-radius source and same-side target data -/

/-- A compact core family for one already chosen source ball.  The
`cthickening` field is the literal positive distance from the frontier: each
core has an open metric buffer still contained in `W`.  `cofinal` is the
compact exhaustion assertion and is the only source-capture fact used by the
filling theorem. -/
structure SourceCoreFamily {X : Type*} [PseudoMetricSpace X] where
  W : Set X
  p : X
  δ : ℝ
  hδ : 0 < δ
  K : ℕ → Set X
  compact : ∀ q, IsCompact (K q)
  mono : Monotone K
  in_source_ball : ∀ q, K q ⊆ W ∩ Metric.ball p δ
  positive_buffer : ∀ q, ∃ ρ > 0,
    Metric.cthickening ρ (K q) ⊆ W
  cofinal : ∀ C : Set X, IsCompact C →
    C ⊆ W ∩ Metric.ball p δ → ∃ q, C ⊆ K q

/-- Same-side target buffers.  They are explicitly contained in the open side
and the prescribed target ball.  `covers_core` intentionally allows the
target index to depend on the captured source index (and hence on the loop). -/
structure TargetBufferFamily {X : Type*} [PseudoMetricSpace X]
    (S : SourceCoreFamily (X := X)) where
  ε : ℝ
  hε : 0 < ε
  hδε : S.δ ≤ ε
  L : ℕ → Set X
  mono : Monotone L
  in_source_ball : ∀ r, L r ⊆ S.W ∩ Metric.ball S.p ε
  covers_core : ∀ q, ∃ r, S.K q ⊆ L r

/-- The complete future certificate consists of the source and target data and
for each source layer a target layer and its actual based inclusion
`mapOfEq` zero statement. No vanishing is demanded of every merely containing
target layer. No layer difference,
collar, or simple-connectivity hypothesis is stored. -/
structure LocalBufferedCoreZeroData {X : Type*} [PseudoMetricSpace X] where
  source : SourceCoreFamily (X := X)
  target : TargetBufferFamily (X := X) source
  kill_core : ∀ q, ∃ r, ∃ hKL : source.K q ⊆ target.L r,
    BasedInclusionMapZero hKL

/-! ## The exact disk bridge -/

/-- Every circle contained in the fixed source `δ`-ball is captured by one
literal source core, transported into one same-side target buffer, and filled
there.  The disk boundary is the original whole circle pointwise, and every
disk value lies in `W ∩ ball p ε`.

The theorem does not assert that `kill_core` holds for the Rauzy open sides;
that is the remaining geometry to be supplied by a future stage. -/
theorem exact_disk_fill_of_local_buffered_zero
    {X : Type*} [PseudoMetricSpace X]
    (D : LocalBufferedCoreZeroData (X := X)) 
    (f : C(PathDisk.Sphere, X))
    (hf : range f ⊆ D.source.W ∩ Metric.ball D.source.p D.source.δ) :
    ∃ q r : ℕ, ∃ F : C(PathDisk.Disk, X),
      F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
      range F ⊆ D.target.L r ∧
      range F ⊆ D.source.W ∩ Metric.ball D.source.p D.target.ε := by
  have hcompact : IsCompact (range f) := isCompact_range f.continuous
  obtain ⟨q, hq⟩ := D.source.cofinal (range f) hcompact hf
  obtain ⟨r, hKL, hzero⟩ := D.kill_core q
  have hfK : ∀ z : PathDisk.Sphere, f z ∈ D.source.K q := by
    intro z
    exact hq ⟨z, rfl⟩
  have hfL : ∀ z : PathDisk.Sphere, f z ∈ D.target.L r := by
    intro z
    exact hKL (hfK z)
  let fK : C(PathDisk.Sphere, ↥(D.source.K q)) :=
    ⟨fun z => ⟨f z, hfK z⟩,
      f.continuous.subtype_mk (fun z => hfK z)⟩
  let fL : C(PathDisk.Sphere, ↥(D.target.L r)) :=
    ⟨fun z => ⟨f z, hfL z⟩,
      f.continuous.subtype_mk (fun z => hfL z)⟩
  let pK : Path
      (⟨f (PathDisk.boundaryPoint 0), hfK (PathDisk.boundaryPoint 0)⟩ :
        D.source.K q)
      (⟨f (PathDisk.boundaryPoint 0), hfK (PathDisk.boundaryPoint 0)⟩ :
        D.source.K q) :=
    ControlledCircle.spherePath fK
  let pL : Path
      (⟨f (PathDisk.boundaryPoint 0), hfL (PathDisk.boundaryPoint 0)⟩ :
        D.target.L r)
      (⟨f (PathDisk.boundaryPoint 0), hfL (PathDisk.boundaryPoint 0)⟩ :
        D.target.L r) :=
    (pK.map (ContinuousMap.inclusion hKL).continuous).cast
      (Subtype.ext rfl) (Subtype.ext rfl)
  have hpL : pL = ControlledCircle.spherePath fL := by
    apply Path.ext
    funext t
    apply Subtype.ext
    rfl
  have hpLnull : pL.Homotopic (Path.refl _) := by
    exact based_inclusion_zero_path_homotopic hKL
      (f (PathDisk.boundaryPoint 0))
      (hfK (PathDisk.boundaryPoint 0))
      (hfL (PathDisk.boundaryPoint 0))
      hzero pK
  let U : C(PathDisk.Disk, ↥(D.target.L r)) := PathDisk.filling hpLnull
  have hboundary :
      U.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = fL := by
    rw [PathDisk.filling_boundary, hpL,
      ControlledCircle.boundary_of_spherePath]
  let F : C(PathDisk.Disk, X) :=
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(D.target.L r), X)).comp U
  have htrace :
      F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f := by
    apply ContinuousMap.ext
    intro z
    obtain ⟨t, rfl⟩ := ControlledCircle.boundaryPoint_surjective z
    have hz := congrArg
      (fun g : C(PathDisk.Sphere, ↥(D.target.L r)) =>
        (g (PathDisk.boundaryPoint t) : X)) hboundary
    simpa [F, fL] using hz
  have hFrange : range F ⊆ D.target.L r := by
    rintro y ⟨z, rfl⟩
    exact (U z).property
  refine ⟨q, r, F, htrace, hFrange, ?_⟩
  exact hFrange.trans (D.target.in_source_ball r)

end RauzyN4.R148LocalBufferedCoreExactFilling
