import RauzyN4.BingArcSquareComplementPaths
import RauzyN4.BingSourceSquareCut
import RauzyN4.BingEuclideanSphereChart
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SphereHomologyVanishing
import Mathlib.Tactic

/-!
Candidate, 2026-11-17. NOT NATIVE VERIFIED.

An actual consumer of the new square-complement path producer:
every nonempty complement component of an arbitrary embedded S^2 has
the entire original sphere as its frontier.  The proof does not assume
Jordan--Brouwer component count, a collar, local flatness, or a frontier
certificate.  In particular, its relative-clopen argument does not use
the claimed frontier equality.

The Euclidean square-complement path is transported through the existing
stereographic embedding.  The omitted pole is removed by the accepted
homological Phragmen--Brouwer theorem, using actual H_1(S^3)=0.

This supplies the original sphere's inclusion in closure U to a later
relative push into U.  It does not supply correct embedded PL bands,
shared seams, or BingSphereStraightening.
-/

noncomputable section
open Set Metric Topology CategoryTheory
open DifferentialGeometry.Topology DifferentialGeometry.Homology
open scoped ContinuousMap unitInterval

namespace RauzyN4.BingSphereSideFrontier

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000

abbrev SourceSphere := BingSourceSquareCut.SourceSphere
abbrev Square := BingSourceSquareCut.Square
abbrev Space3 := BingEuclideanSphereChart.Space3
abbrev Sphere3 := BingEuclideanSphereChart.Sphere3

/-- Removing the actual omitted pole from a complement path in S^3.
The second path and ambient H_1 input are produced here. -/
theorem euclidean_complement_joined_of_sphere_image_joined
    (K : Set Space3)
    (hK : IsClosed (BingEuclideanSphereChart.embed '' K))
    {x y : Space3}
    (hxy : JoinedIn (BingEuclideanSphereChart.embed '' K)ᶜ
      (BingEuclideanSphereChart.embed x) (BingEuclideanSphereChart.embed y)) :
    JoinedIn Kᶜ x y := by
  letI : LocallyPathConnectedSpace Sphere3 :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Sphere3
  have hdisjoint : Disjoint (BingEuclideanSphereChart.embed '' K)
      ({BingEuclideanSphereChart.northPole} : Set Sphere3) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨w, hw, rfl⟩ hz
    exact BingEuclideanSphereChart.embed_ne_northPole w hz
  have hpole : JoinedIn ({BingEuclideanSphereChart.northPole} : Set Sphere3)ᶜ
      (BingEuclideanSphereChart.embed x) (BingEuclideanSphereChart.embed y) := by
    letI := spherePuncture_contractible BingEuclideanSphereChart.northPole
    exact (joinedIn_iff_joined (BingEuclideanSphereChart.embed_ne_northPole x)
      (BingEuclideanSphereChart.embed_ne_northPole y)).mpr
        (PathConnectedSpace.joined _ _)
  have hH : Subsingleton (integralSingularHomology 1 Sphere3) :=
    integralSphereHomology_subsingleton 3 1 (EuclideanSpace ℝ (Fin 4))
      (by simp) (by decide) (by decide)
  have havoids := BingHomologicalPB.joinedIn_compl_union_of_homologyOne_subsingleton
    (BingEuclideanSphereChart.embed '' K) {BingEuclideanSphereChart.northPole}
    hK isClosed_singleton hdisjoint hH hxy hpole
  have himage : BingEuclideanSphereChart.embed '' Kᶜ =
      (BingEuclideanSphereChart.embed '' K ∪ {BingEuclideanSphereChart.northPole})ᶜ := by
    rw [Set.image_compl_eq_range_sdiff_image BingEuclideanSphereChart.embed_injective,
      BingEuclideanSphereChart.embed_range]
    ext z
    simp only [mem_sdiff, mem_compl_iff, mem_union]
    tauto
  rw [← himage] at havoids
  exact BingEuclideanSphereChart.joinedIn_image_iff.mp havoids

/-- An actual arbitrary embedded square in Euclidean three-space does
not separate its ambient space.  No tame square is assumed. -/
theorem euclidean_square_complement_joined
    (f : C(Square, Space3)) (hf : IsEmbedding f)
    {x y : Space3} (hx : x ∈ (range f)ᶜ) (hy : y ∈ (range f)ᶜ) :
    JoinedIn (range f)ᶜ x y := by
  let g : C(Square, Sphere3) := BingEuclideanSphereChart.embed.comp f
  have hg : IsEmbedding g :=
    BingEuclideanSphereChart.embed_isOpenEmbedding.isEmbedding.comp hf
  have hgrange : range g = BingEuclideanSphereChart.embed '' range f := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨f t, ⟨t, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨t, rfl⟩, rfl⟩
      exact ⟨t, rfl⟩
  have hxg : BingEuclideanSphereChart.embed x ∈ (range g)ᶜ := by
    rintro ⟨t, ht⟩
    exact hx ⟨t, BingEuclideanSphereChart.embed_injective ht⟩
  have hyg : BingEuclideanSphereChart.embed y ∈ (range g)ᶜ := by
    rintro ⟨t, ht⟩
    exact hy ⟨t, BingEuclideanSphereChart.embed_injective ht⟩
  have hpath := BingArcSquareComplementPaths.sphere3_square_complement_joined g hg hxg hyg
  have hclosed : IsClosed (BingEuclideanSphereChart.embed '' range f) := by
    rw [← hgrange]
    exact (isCompact_range g.continuous).isClosed
  apply euclidean_complement_joined_of_sphere_image_joined (range f) hclosed
  simpa only [hgrange] using hpath

section General

variable {X : Type} [MetricSpace X] [LocallyPathConnectedSpace X]

/-- A component of an open set is relatively closed in that open set.
This proof uses only open components and the closure neighborhood test;
it does not appeal to any sphere or frontier statement. -/
theorem closure_component_inter_open_subset
    {O : Set X} (hO : IsOpen O) (a : X) :
    closure (connectedComponentIn O a) ∩ O ⊆ connectedComponentIn O a := by
  intro z hz
  have hDz : IsOpen (connectedComponentIn O z) := hO.connectedComponentIn
  have hzD : z ∈ connectedComponentIn O z := mem_connectedComponentIn hz.2
  obtain ⟨w, hwD, hwC⟩ :=
    mem_closure_iff.mp hz.1 (connectedComponentIn O z) hDz hzD
  have heq : connectedComponentIn O z = connectedComponentIn O a :=
    (connectedComponentIn_eq hwD).trans (connectedComponentIn_eq hwC).symm
  exact heq ▸ hzD

/-- The original sphere lies in the closure of every actual nonempty
complement component.  Only actual square nonseparation is used.

If a cap avoided closure U, the square cut K contains the rest of the
sphere.  In K^c the set U equals closure U intersect K^c: every extra
sphere point is in the avoided cap.  Thus U is genuinely relatively
clopen in K^c, contradicting the constructed path from U to the cap pole.
-/
theorem range_subset_closure_component_of_square_nonseparation
    (e : C(SourceSphere, X)) (he : IsEmbedding e)
    (hSquare : ∀ (d : C(Square, X)), IsEmbedding d →
      ∀ x y : X, x ∈ (range d)ᶜ → y ∈ (range d)ᶜ → JoinedIn (range d)ᶜ x y)
    {a : X} (ha : a ∈ (range e)ᶜ) :
    range e ⊆ closure (connectedComponentIn (range e)ᶜ a) := by
  rintro p ⟨q, rfl⟩
  classical
  let U := connectedComponentIn (range e)ᶜ a
  have hComplOpen : IsOpen (range e)ᶜ :=
    (isCompact_range e.continuous).isClosed.isOpen_compl
  have hUOpen : IsOpen U := hComplOpen.connectedComponentIn
  have haU : a ∈ U := mem_connectedComponentIn ha
  by_contra hp
  have hp' : e q ∈ (closure U)ᶜ := hp
  obtain ⟨r, hr, hrsub⟩ :=
    Metric.isOpen_iff.mp isClosed_closure.isOpen_compl (e q) hp'
  obtain ⟨d, hd, hdsub, hdq, hcap⟩ :=
    BingSourceSquareCut.exists_square_cut e he q hr
  let Z := ↥((range d)ᶜ)
  let W : Set Z := Subtype.val ⁻¹' U
  have hUsub : U ⊆ (range d)ᶜ := by
    intro z hz hzd
    exact connectedComponentIn_subset (range e)ᶜ a hz (hdsub hzd)
  have haZ : a ∈ (range d)ᶜ := hUsub haU
  have hWOpen : IsOpen W := hUOpen.preimage continuous_subtype_val
  have hWClosure : W = Subtype.val ⁻¹' closure U := by
    ext z
    constructor
    · exact fun hz => subset_closure hz
    · intro hz
      have hzOutside : z.val ∈ (range e)ᶜ := by
        intro hzSphere
        exact (hrsub (hcap ⟨hzSphere, z.property⟩)) hz
      exact closure_component_inter_open_subset hComplOpen a ⟨hz, hzOutside⟩
  have hWClosed : IsClosed W := by
    rw [hWClosure]
    exact isClosed_closure.preimage continuous_subtype_val
  have hpath := (hSquare d hd a (e q) haZ hdq).joined_subtype
  obtain ⟨path⟩ := hpath
  have hRange : range path ⊆ W :=
    (isPreconnected_range path.continuous).subset_isClopen ⟨hWClosed, hWOpen⟩
      ⟨⟨a, haZ⟩, ⟨0, path.source⟩, haU⟩
  have hpU : e q ∈ U := hRange ⟨1, path.target⟩
  exact connectedComponentIn_subset (range e)ᶜ a hpU ⟨q, rfl⟩

/-- Exact frontier equality, with the lower inclusion supplied by the
actual preceding path construction and the upper inclusion by relative
closedness of an open complement component. -/
theorem frontier_component_eq_range_of_square_nonseparation
    (e : C(SourceSphere, X)) (he : IsEmbedding e)
    (hSquare : ∀ (d : C(Square, X)), IsEmbedding d →
      ∀ x y : X, x ∈ (range d)ᶜ → y ∈ (range d)ᶜ → JoinedIn (range d)ᶜ x y)
    {a : X} (ha : a ∈ (range e)ᶜ) :
    frontier (connectedComponentIn (range e)ᶜ a) = range e := by
  have hComplOpen : IsOpen (range e)ᶜ :=
    (isCompact_range e.continuous).isClosed.isOpen_compl
  have hUOpen : IsOpen (connectedComponentIn (range e)ᶜ a) := hComplOpen.connectedComponentIn
  have hClosure := range_subset_closure_component_of_square_nonseparation e he hSquare ha
  ext z
  constructor
  · intro hz
    by_contra hzOutside
    have hzU := closure_component_inter_open_subset hComplOpen a ⟨hz.1, hzOutside⟩
    exact hz.2 (hUOpen.interior_eq.symm ▸ hzU)
  · intro hz
    refine ⟨hClosure hz, ?_⟩
    intro hzInterior
    exact connectedComponentIn_subset (range e)ᶜ a (interior_subset hzInterior) hz

end General

/-- An actual arbitrary embedded sphere in S^3 is the frontier of each
of its nonempty complement components.  Component count is not assumed. -/
theorem sphere3_frontier_component_eq_range
    (e : C(SourceSphere, Sphere3)) (he : IsEmbedding e)
    {a : Sphere3} (ha : a ∈ (range e)ᶜ) :
    frontier (connectedComponentIn (range e)ᶜ a) = range e := by
  letI : LocallyPathConnectedSpace Sphere3 :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Sphere3
  exact frontier_component_eq_range_of_square_nonseparation e he
    (fun d hd x y hx hy =>
      BingArcSquareComplementPaths.sphere3_square_complement_joined d hd hx hy) ha

/-- The Euclidean theorem is on the original sphere and the original
Euclidean connectedComponentIn, with no spherical metric substitution. -/
theorem euclidean_frontier_component_eq_range
    (e : C(SourceSphere, Space3)) (he : IsEmbedding e)
    {a : Space3} (ha : a ∈ (range e)ᶜ) :
    frontier (connectedComponentIn (range e)ᶜ a) = range e := by
  exact frontier_component_eq_range_of_square_nonseparation e he
    (fun d hd x y hx hy => euclidean_square_complement_joined d hd hx hy) ha

/-- The direct closure-valued input consumed by a relative side push. -/
theorem euclidean_range_subset_closure_component
    (e : C(SourceSphere, Space3)) (he : IsEmbedding e)
    {a : Space3} (ha : a ∈ (range e)ᶜ) :
    range e ⊆ closure (connectedComponentIn (range e)ᶜ a) := by
  intro x hx
  have hxFrontier : x ∈ frontier (connectedComponentIn (range e)ᶜ a) :=
    (euclidean_frontier_component_eq_range e he ha).symm.subset hx
  exact hxFrontier.1

end RauzyN4.BingSphereSideFrontier
