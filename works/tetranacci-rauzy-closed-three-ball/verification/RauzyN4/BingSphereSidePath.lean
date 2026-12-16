import RauzyN4.BingSourceSquareCut
import RauzyN4.BingHomologicalPB
import RauzyN4.BingSidePathHomology
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Tactic

/-!
Proof development, 2026-11-16. Verification status is recorded in the checkpoint receipts.

This file produces actual small paths in the complement of an arbitrary
embedded standard two-sphere.  Its three project imports are the proposed
canonical module names of the accompanying local candidates.

The general metric-space theorem has an explicit square-complement H_1
hypothesis.  The concrete Sphere3 theorem discharges that hypothesis with
the arbitrary-embedding square theorem; it also constructs the ambient
locally-path-connected instance from the actual sphere charted space.

The two paths needed by homological Phragmen--Brouwer are produced from:
  * the given actual path in the whole sphere complement, and
  * a genuinely path-connected neighborhood of the specified sphere point.
No small complement path, ambient collar, PL approximation, or relative
push is assumed.  The output is an actual JoinedIn in the prescribed small
ball intersected with the original complement.

Kernel verification and the import-closure audit are recorded in the checkpoint receipts.
-/

noncomputable section
open Set Topology Metric
open DifferentialGeometry.Topology
open scoped ContinuousMap unitInterval

namespace RauzyN4.BingSphereSidePath

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

abbrev SourceSphere := BingSourceSquareCut.SourceSphere
abbrev Square := BingSourceSquareCut.Square
abbrev Sphere3 := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- Lift a real path into a subtype while retaining its actual carrier.
The subset premise is proved from the constructed geometric sets below. -/
theorem joinedIn_subtype_of_subset
    {X : Type} [TopologicalSpace X] {A B : Set X} (hAB : A ⊆ B)
    {x y : X} (hx : x ∈ B) (hy : y ∈ B) (h : JoinedIn A x y) :
    JoinedIn (Subtype.val ⁻¹' A : Set B) (⟨x, hx⟩ : B) (⟨y, hy⟩ : B) := by
  obtain ⟨p, hp⟩ := h
  let p' : Path (⟨x, hx⟩ : B) (⟨y, hy⟩ : B) :=
    { toFun := fun t => ⟨p t, hAB (hp t)⟩
      continuous_toFun := by fun_prop
      source' := by apply Subtype.ext; exact p.source
      target' := by apply Subtype.ext; exact p.target }
  exact ⟨p', fun t => hp t⟩

variable {X : Type} [MetricSpace X]

/-- A small sphere-complement path is constructed from the original
embedding, actual square-complement homology, and an existing path in the
whole complement.  The second PB path is obtained from an actual
path-connected neighborhood, not supplied as a local path hypothesis. -/
theorem exists_small_path_of_square_complement_homology
    [LocallyPathConnectedSpace X]
    (e : C(SourceSphere, X)) (he : IsEmbedding e)
    (hSquare : ∀ (d : C(Square, X)), IsEmbedding d →
      Subsingleton (integralSingularHomology 1 ↥((range d)ᶜ)))
    (q : SourceSphere) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ epsilon ∧
      ∀ x y : X,
        x ∈ ball (e q) delta → y ∈ ball (e q) delta →
        JoinedIn (range e)ᶜ x y →
        JoinedIn (ball (e q) epsilon ∩ (range e)ᶜ) x y := by
  classical
  obtain ⟨d, gap, hd, hdsub, _hdq, hcap, hgap, hgap_le, hgap_avoid⟩ :=
    BingSourceSquareCut.exists_square_cut_with_gap e he q hepsilon
  have hgap_nhds : ball (e q) gap ∈ 𝓝 (e q) :=
    isOpen_ball.mem_nhds (mem_ball_self hgap)
  obtain ⟨V, ⟨hV_nhds, hV_path⟩, hV_sub⟩ :=
    (path_connected_basis (e q)).mem_iff.mp hgap_nhds
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp hV_nhds
  have hV_avoid : V ⊆ (range d)ᶜ := hV_sub.trans hgap_avoid
  have hV_small : V ⊆ ball (e q) epsilon :=
    hV_sub.trans (ball_subset_ball hgap_le)
  have hQ_closed : IsClosed (range d) := (isCompact_range d.continuous).isClosed
  have hS_closed : IsClosed (range e) := (isCompact_range e.continuous).isClosed
  let Z := ↥((range d)ᶜ)
  letI : LocallyPathConnectedSpace Z :=
    hQ_closed.isOpen_compl.locallyPathConnectedSpace
  let C : Set Z := Subtype.val ⁻¹' range e
  let F : Set Z := Subtype.val ⁻¹' (ball (e q) epsilon)ᶜ
  have hC : IsClosed C := hS_closed.preimage continuous_subtype_val
  have hF : IsClosed F := isOpen_ball.isClosed_compl.preimage continuous_subtype_val
  have hCF : Disjoint C F := by
    apply Set.disjoint_left.mpr
    intro z hzC hzF
    change z.val ∈ range e at hzC
    change z.val ∉ ball (e q) epsilon at hzF
    exact hzF (hcap ⟨hzC, z.property⟩)
  have hH : Subsingleton (integralSingularHomology 1 Z) := hSquare d hd
  refine ⟨min r epsilon, lt_min hr hepsilon, min_le_right _ _, ?_⟩
  intro x y hx hy hxy
  have hxV : x ∈ V := hr_sub ((ball_subset_ball (min_le_left _ _)) hx)
  have hyV : y ∈ V := hr_sub ((ball_subset_ball (min_le_left _ _)) hy)
  have hxQ : x ∈ (range d)ᶜ := hV_avoid hxV
  have hyQ : y ∈ (range d)ᶜ := hV_avoid hyV
  let xZ : Z := ⟨x, hxQ⟩
  let yZ : Z := ⟨y, hyQ⟩
  have hCpath : JoinedIn Cᶜ xZ yZ := by
    change JoinedIn (Subtype.val ⁻¹' (range e)ᶜ : Set Z) xZ yZ
    exact joinedIn_subtype_of_subset
      (compl_subset_compl.mpr hdsub) hxQ hyQ hxy
  have hVxy : JoinedIn V x y := hV_path.joinedIn x hxV y hyV
  have hFpath : JoinedIn Fᶜ xZ yZ := by
    have hLift := joinedIn_subtype_of_subset hV_avoid hxQ hyQ hVxy
    apply hLift.mono
    intro z hz
    change ¬¬(z.val ∈ ball (e q) epsilon)
    exact not_not.mpr (hV_small hz)
  have hJoined :=
    BingHomologicalPB.joinedIn_compl_union_of_homologyOne_subsingleton
      C F hC hF hCF hH hCpath hFpath
  have hImage :
      Subtype.val '' (C ∪ F)ᶜ ⊆ ball (e q) epsilon ∩ (range e)ᶜ := by
    rintro z ⟨w, hw, rfl⟩
    have hwC : w ∉ C := fun hc => hw (Or.inl hc)
    have hwF : w ∉ F := fun hf => hw (Or.inr hf)
    have hwBall : w.val ∈ ball (e q) epsilon := by
      by_contra hn
      exact hwF hn
    exact ⟨hwBall, hwC⟩
  exact (hJoined.map continuous_subtype_val).mono hImage

/-- For the actual standard S^3 ambient, both remaining general-space
inputs are produced: the sphere's charted-space LPC instance, and H_1 of
every actual embedded square complement. -/
theorem exists_small_path_on_sphere3
    (e : C(SourceSphere, Sphere3)) (he : IsEmbedding e)
    (q : SourceSphere) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ epsilon ∧
      ∀ x y : Sphere3,
        x ∈ ball (e q) delta → y ∈ ball (e q) delta →
        JoinedIn (range e)ᶜ x y →
        JoinedIn (ball (e q) epsilon ∩ (range e)ᶜ) x y := by
  letI : LocallyPathConnectedSpace Sphere3 :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Sphere3
  exact exists_small_path_of_square_complement_homology e he
    (fun d hd =>
      BingSidePathHomology.sphere_square_complement_homology_subsingleton d hd 0)
    q hepsilon

/-- The actual S^3 producer also works in an arbitrary prescribed open
neighborhood.  This is convenient for the image of a Euclidean ball under
the open stereographic chart, without replacing that image by an equal
round ball in the sphere metric. -/
theorem exists_small_path_on_sphere3_of_isOpen
    (e : C(SourceSphere, Sphere3)) (he : IsEmbedding e)
    (q : SourceSphere) {W : Set Sphere3} (hW : IsOpen W) (hqW : e q ∈ W) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ x y : Sphere3,
        x ∈ ball (e q) delta → y ∈ ball (e q) delta →
        JoinedIn (range e)ᶜ x y →
        JoinedIn (W ∩ (range e)ᶜ) x y := by
  obtain ⟨epsilon, hepsilon, hball⟩ := Metric.isOpen_iff.mp hW (e q) hqW
  obtain ⟨delta, hdelta, _hdelta_le, hjoin⟩ :=
    exists_small_path_on_sphere3 e he q hepsilon
  refine ⟨delta, hdelta, ?_⟩
  intro x y hx hy hxy
  apply (hjoin x y hx hy hxy).mono
  intro z hz
  exact ⟨hball hz.1, hz.2⟩

/-- A component version with no input path.  The original component is
open and connected, hence path connected; the produced small path is
proved to remain in that same component by connectedness of its image.
The common delta is chosen before every component basepoint and both
endpoints.  This does not connect points in different components. -/
theorem exists_small_path_in_component_on_sphere3
    (e : C(SourceSphere, Sphere3)) (he : IsEmbedding e)
    (q : SourceSphere) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ epsilon ∧
      ∀ a x y : Sphere3,
        x ∈ ball (e q) delta ∩ connectedComponentIn (range e)ᶜ a →
        y ∈ ball (e q) delta ∩ connectedComponentIn (range e)ᶜ a →
        JoinedIn (ball (e q) epsilon ∩ connectedComponentIn (range e)ᶜ a) x y := by
  letI : LocallyPathConnectedSpace Sphere3 :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Sphere3
  obtain ⟨delta, hdelta, hdelta_le, hjoin⟩ :=
    exists_small_path_on_sphere3 e he q hepsilon
  refine ⟨delta, hdelta, hdelta_le, ?_⟩
  intro a x y hx hy
  have hComplOpen : IsOpen (range e)ᶜ :=
    (isCompact_range e.continuous).isClosed.isOpen_compl
  have hUOpen : IsOpen (connectedComponentIn (range e)ᶜ a) :=
    hComplOpen.connectedComponentIn
  have hUConnected : IsConnected (connectedComponentIn (range e)ᶜ a) :=
    ⟨⟨x, hx.2⟩, isPreconnected_connectedComponentIn⟩
  have hUPath : IsPathConnected (connectedComponentIn (range e)ᶜ a) :=
    hUOpen.isConnected_iff_isPathConnected.mp hUConnected
  have hxy : JoinedIn (range e)ᶜ x y :=
    (hUPath.joinedIn x hx.2 y hy.2).mono (connectedComponentIn_subset _ _)
  obtain ⟨p, hp⟩ := hjoin x y hx.1 hy.1 hxy
  have hKeep : range p ⊆ connectedComponentIn (range e)ᶜ x :=
    (isPreconnected_range p.continuous).subset_connectedComponentIn
      ⟨0, p.source⟩ (by rintro z ⟨t, rfl⟩; exact (hp t).2)
  have hComponent :
      connectedComponentIn (range e)ᶜ a = connectedComponentIn (range e)ᶜ x :=
    connectedComponentIn_eq hx.2
  refine ⟨p, ?_⟩
  intro t
  refine ⟨(hp t).1, ?_⟩
  rw [hComponent]
  exact hKeep ⟨t, rfl⟩

end RauzyN4.BingSphereSidePath
