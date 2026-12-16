/- One import load for exact source units; public declaration names are retained.
   Original unit hashes are in COMPONENT_SOURCES.json. No final ball goal is asserted. -/
import DifferentialGeometry.Topology.PiecewiseLinear.SingularGeneralPosition
import DifferentialGeometry.Topology.PiecewiseLinear.MapApproximation
import DifferentialGeometry.Topology.PiecewiseLinear.PLImage
import RauzyN4.BingSphereSidePush
import RauzyN4.OriginalComplementOneULCCertified
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic
import DifferentialGeometry.Topology.PiecewiseLinear.SimplexBoundaryImage
import DifferentialGeometry.Topology.Simplex.NormedBall
import RauzyN4.BingSideNeighborhoodKernel
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.TietzeExtension
import RauzyN4.BingFiniteRelativePush
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.LocPathConnected
import DifferentialGeometry.Topology.VanKampen.CoveredPath
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import RauzyN4.BingClosedSideNeighborhoodRetraction
import DifferentialGeometry.Topology.CompactSetConnectedNeighborhood
import DifferentialGeometry.Topology.Connected.BallComplement
import RauzyN4.BingSurfaceCompressionKernel
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Geometry.Manifold.Instances.Sphere
import DifferentialGeometry.Topology.InvarianceOfDomainManifold
import RauzyN4.BingInteriorCoreOriginal
import RauzyN4.OriginalBallSide

section OriginBingEmbeddedGraphApproximation

/-!
Actual source-parametrized finite graph approximation in the literal original
inside. The one-dimensional complex is subdivided internally. Generic vertex
positions are produced internally. Global injectivity uses affine independence
of the union of any two source faces, not merely injectivity on each face.

This does not produce spanning disks for the two-dimensional faces and does
not assert any final closed-ball or ambient-ball conclusion.

Prepared for supervisor compilation; NOT YET KERNEL VERIFIED.
-/

noncomputable section
open Set Topology Metric
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingEmbeddedGraphApproximation

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

abbrev E3 := EuclideanSpace ℝ (Fin 3)

section FiniteGraph

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- Any two source faces admit one common affine left inverse. This is a
global injectivity test; disjoint edges cannot cross in the target. -/
theorem injOn_simplicialMap_of_pairwise_face_independent [DecidableEq V]
    (K : Geometry.SimplicialComplex ℝ V) (φ : V → E3)
    (hpair : ∀ s ∈ K.faces, ∀ t ∈ K.faces,
      AffineIndependent ℝ (fun v : (s ∪ t : Finset V) => φ (v : V))) :
    InjOn (simplicialMap K φ) K.space := by
  classical
  intro x hx y hy hxy
  obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hx
  obtain ⟨t, ht, hyt⟩ := K.mem_space_iff.mp hy
  let u : Finset V := s ∪ t
  have hAI := (affineIndependent_image_iff u φ).mp (hpair s hs t ht)
  let ψ : E3 → V := Function.invFunOn φ (u : Set V)
  obtain ⟨A, hA⟩ := exists_affineMap_eqOn hAI.2 ψ
  have hleft (v : V) (hv : v ∈ u) : A (φ v) = v := by
    refine (hA (φ v) ?_).trans (hAI.1.leftInvOn_invFunOn hv)
    simp only [Finset.mem_image]
    exact ⟨v, hv, rfl⟩
  have recover (a : Finset V) (ha : a ∈ K.faces) (hau : a ⊆ u)
      (z : V) (hz : z ∈ convexHull ℝ (a : Set V)) :
      A (simplicialMap K φ z) = z := by
    rw [simplicialMap_eq_of_mem K φ ha hz,
      affineMap_apply_sum_smul_comp A φ (sum_weights hz)]
    calc
      (∑ v ∈ a, weights a z v • A (φ v)) =
          ∑ v ∈ a, weights a z v • v := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [hleft v (hau hv)]
      _ = z := sum_weights_smul hz
  calc
    x = A (simplicialMap K φ x) :=
      (recover s hs Finset.subset_union_left x hxs).symm
    _ = A (simplicialMap K φ y) := congrArg A hxy
    _ = y := recover t ht Finset.subset_union_right y hyt

/-- A continuous map on any specified finite one-dimensional polyhedron has
an arbitrarily close PL embedding in three-space. Both subdivision and all
generic target vertices are constructed. -/
theorem exists_close_PL_embedding
    (K : Geometry.SimplicialComplex ℝ V) [Finite K.faces]
    (hdim : ∀ s ∈ K.faces, s.card ≤ 2)
    (f : V → E3) (hf : ContinuousOn f K.space)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : V → E3,
      IsPLHomeomorphOn g K.space (g '' K.space) ∧
      ∀ x ∈ K.space, dist (g x) (f x) < ε := by
  classical
  have hcompact : IsCompact K.space := (isPolyhedron_space K).isCompact
  have huc : UniformContinuousOn f K.space :=
    hcompact.uniformContinuousOn_of_continuous hf
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.uniformContinuousOn_iff.mp huc (ε / 4) (by positivity)
  obtain ⟨R, hR, hRfin, hRdim, hRmesh⟩ :=
    exists_isSubdivision_diam_lt K (N := 1) hdim hδ
  letI : Finite R.faces := hRfin.to_subtype
  have hvertices : R.vertices.Finite :=
    Set.Finite.preimage Finset.singleton_injective.injOn (Set.toFinite R.faces)
  let W : Finset V := hvertices.toFinset
  have hfaces : ∀ s ∈ R.faces, s ⊆ W := by
    intro s hs v hv
    apply hvertices.mem_toFinset.mpr
    exact R.down_closed hs (Finset.singleton_subset_iff.mpr hv)
      (Finset.singleton_nonempty v)
  obtain ⟨φ, _, hφclose, hφind⟩ :=
    exists_small_affineIndependent_subsets W f (show 0 < ε / 4 by positivity)
  have hinj : InjOn (simplicialMap R φ) R.space := by
    apply injOn_simplicialMap_of_pairwise_face_independent
    intro s hs t ht
    apply hφind (s ∪ t) (Finset.union_subset (hfaces s hs) (hfaces t ht))
    have hcard := Finset.card_union_le s t
    have hsbound := hRdim s hs
    have htbound := hRdim t ht
    norm_num [E3] at ⊢
    omega
  have hpl : IsPiecewiseAffineOn (simplicialMap R φ) K.space := by
    simpa only [hR.space_eq] using isPiecewiseAffineOn_simplicialMap R φ
  have hinjK : InjOn (simplicialMap R φ) K.space := by
    simpa only [hR.space_eq] using hinj
  refine ⟨simplicialMap R φ,
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn
      (isPolyhedron_space K) hpl hinjK.bijOn_image, ?_⟩
  intro x hx
  have hxR : x ∈ R.space := hR.space_eq.symm ▸ hx
  let s := carrierFace R x
  have hs : s ∈ R.faces := carrierFace_mem hxR
  have hxs : x ∈ convexHull ℝ (s : Set V) := mem_convexHull_carrierFace hxR
  have hbdd : Bornology.IsBounded (convexHull ℝ (s : Set V)) :=
    isBounded_convexHull.mpr s.finite_toSet.isBounded
  have hnear : (s.image φ : Set E3) ⊆ ball (f x) (ε / 2) := by
    intro z hz
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
    have hvK : v ∈ K.space := hR.space_eq ▸
      R.convexHull_subset_space hs (subset_convexHull ℝ _ hv)
    have hdist : dist v x < δ :=
      (dist_le_diam_of_mem hbdd (subset_convexHull ℝ _ hv) hxs).trans_lt (hRmesh s hs)
    have hvf := hclose v hvK x hx hdist
    apply mem_ball.mpr
    have htri := dist_triangle (φ v) (f v) (f x)
    linarith [hφclose v]
  have hconv : convexHull ℝ (s.image φ : Set E3) ⊆ ball (f x) (ε / 2) :=
    convexHull_min hnear (convex_ball _ _)
  have hb := mem_ball.mp (hconv (simplicialMap_mem_convexHull_image R φ hs hxs))
  linarith

/-- The complete compact image stays in a prescribed open region. The
available clearance is paid before the PL approximation. -/
theorem exists_close_PL_embedding_in_open
    (K : Geometry.SimplicialComplex ℝ V) [Finite K.faces]
    (hdim : ∀ s ∈ K.faces, s.card ≤ 2)
    (f : V → E3) (hf : ContinuousOn f K.space)
    {U : Set E3} (hU : IsOpen U) (hmap : MapsTo f K.space U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : V → E3,
      IsPLHomeomorphOn g K.space (g '' K.space) ∧
      MapsTo g K.space U ∧
      ∀ x ∈ K.space, dist (g x) (f x) < ε := by
  have hcompact : IsCompact (f '' K.space) :=
    (isPolyhedron_space K).isCompact.image_of_continuousOn hf
  obtain ⟨δ, hδ, hδU⟩ := hcompact.exists_cthickening_subset_open hU hmap.image_subset
  obtain ⟨g, hg, hclose⟩ := exists_close_PL_embedding K hdim f hf (lt_min hε hδ)
  refine ⟨g, hg, ?_, fun x hx => (hclose x hx).trans_le (min_le_left ε δ)⟩
  intro x hx
  exact hδU (mem_cthickening_of_dist_le _ _ δ _ ⟨x, hx, rfl⟩
    ((hclose x hx).trans_le (min_le_right ε δ)).le)

end FiniteGraph

section Original

open R148ActualEuclideanBoundarySphere

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- The graph is placed in the literal original Inside with the original
boundary parameter at every source point. No graph embedding or small-mesh
certificate is supplied by the caller. A single function handles all shared
vertices and edges. The caller's `p` merely specifies which original boundary
parameters the fixed source graph represents. -/
theorem original_inside_parametrized_graph_embedding
    (K : Geometry.SimplicialComplex ℝ V) [Finite K.faces]
    (hdim : ∀ s ∈ K.faces, s.card ≤ 2)
    (p : C(K.space, StandardSphere)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : V → E3,
      IsPLHomeomorphOn g K.space (g '' K.space) ∧
      MapsTo g K.space euclideanInside ∧
      ∀ x : K.space, dist (g x.val) (boundaryEmbedding (p x)) < ε := by
  classical
  obtain ⟨a, ha⟩ := euclideanInside_isConnected.nonempty
  have ha' : a ∈ (range boundaryEmbedding)ᶜ :=
    boundaryEmbedding_range.symm ▸ actualComplementPair.left_subset_compl ha
  have hcomponent : connectedComponentIn (range boundaryEmbedding)ᶜ a = euclideanInside := by
    rw [boundaryEmbedding_range, connectedComponentIn_eq_inside ha]
  obtain ⟨F, hFI, hFe⟩ :=
    BingSphereSidePush.exists_sphere_map_into_component
      boundaryEmbedding boundaryEmbedding_isClosedEmbedding.isEmbedding a ha'
      OriginalComplementOneULCCertified.boundary_embedding_small_circle_filling
      (show 0 < ε / 2 by positivity)
  let f : V → E3 := fun x => if hx : x ∈ K.space then F (p ⟨x, hx⟩) else 0
  have heq (x : K.space) : f x.val = F (p x) := by simp [f, x.property]
  have hf : ContinuousOn f K.space := by
    apply continuousOn_iff_continuous_restrict.mpr
    have h := F.continuous.comp p.continuous
    exact h.congr fun x => (heq x).symm
  have hmap : MapsTo f K.space euclideanInside := by
    intro x hx
    rw [heq ⟨x, hx⟩]
    exact hcomponent ▸ hFI (mem_range_self (p ⟨x, hx⟩))
  obtain ⟨g, hg, hgI, hgclose⟩ :=
    exists_close_PL_embedding_in_open K hdim f hf euclideanInside_isOpen hmap
      (show 0 < ε / 2 by positivity)
  refine ⟨g, hg, hgI, ?_⟩
  intro x
  have hc := hgclose x.val x.property
  rw [heq x] at hc
  have hd := hFe (p x)
  have ht := dist_triangle (g x.val) (F (p x)) (boundaryEmbedding (p x))
  linarith

end Original

end RauzyN4.BingEmbeddedGraphApproximation

end
end OriginBingEmbeddedGraphApproximation

section OriginBingOriginalSphereGraph

/-!
A genuinely fine, original-boundary-labelled finite graph in the actual Inside.

The WHOLE two-dimensional tetrahedron boundary is subdivided before taking its
one-skeleton. Every original boundary point is therefore close to an actual
graph point. The fixed tetrahedron-to-round-sphere homeomorphism is used at
all stages and all graph points. No fine triangulation, graph placement, or
reference boundary correspondence is assumed from the caller.

This is a one-skeleton producer. It does not assert compatible embedded face
disks or a closed-three-ball conclusion.
Prepared for supervisor compilation; NOT YET KERNEL VERIFIED.
-/

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingOriginalSphereGraph

open R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

abbrev V := Fin 4 → ℝ

/-- The literal vertices and edges of a specified source complex. -/
def oneSkeleton (K : Geometry.SimplicialComplex ℝ V) :
    Geometry.SimplicialComplex ℝ V where
  faces := {s | s ∈ K.faces ∧ s.card ≤ 2}
  isRelLowerSet_faces := by
    rintro s ⟨hs, hcard⟩
    exact ⟨K.nonempty_of_mem_faces hs, fun t hts ht =>
      ⟨K.down_closed hs hts ht, (Finset.card_le_card hts).trans hcard⟩⟩
  indep := fun hs => K.indep hs.1
  inter_subset_convexHull := fun hs ht => K.inter_subset_convexHull hs.1 ht.1

theorem oneSkeleton_faces_finite (K : Geometry.SimplicialComplex ℝ V)
    (hfin : K.faces.Finite) : (oneSkeleton K).faces.Finite :=
  hfin.subset (fun _ hs => hs.1)

theorem oneSkeleton_space_subset (K : Geometry.SimplicialComplex ℝ V) :
    (oneSkeleton K).space ⊆ K.space := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := (oneSkeleton K).mem_space_iff.mp hx
  exact K.convexHull_subset_space hs.1 hxs

theorem face_vertex_mem_oneSkeleton (K : Geometry.SimplicialComplex ℝ V)
    {s : Finset V} (hs : s ∈ K.faces) {v : V} (hv : v ∈ s) :
    v ∈ (oneSkeleton K).space := by
  have hsingle : {v} ∈ (oneSkeleton K).faces :=
    ⟨K.down_closed hs (Finset.singleton_subset_iff.mpr hv)
      (Finset.singleton_nonempty v), by simp⟩
  exact (oneSkeleton K).convexHull_subset_space hsingle
    (subset_convexHull ℝ _ (Finset.mem_singleton_self v))

/-- One fixed polyhedral source sphere in four barycentric coordinates. -/
def tetrahedronBoundary : Geometry.SimplicialComplex ℝ V :=
  simplexBoundary (stdVertices 2) (stdVertices_affineIndependent 2)

theorem tetrahedronBoundary_faces_finite : tetrahedronBoundary.faces.Finite :=
  simplexBoundary_faces_finite _ _

instance tetrahedronBoundary_finite_faces : Finite tetrahedronBoundary.faces :=
  tetrahedronBoundary_faces_finite.to_subtype

theorem tetrahedronBoundary_face_card {s : Finset V}
    (hs : s ∈ tetrahedronBoundary.faces) : s.card ≤ 3 := by
  change s ⊆ stdVertices 2 ∧ s.Nonempty ∧ s ≠ stdVertices 2 at hs
  have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs.1, hs.2.2⟩)
  rw [card_stdVertices] at hlt
  omega

/-- Flatten the standard simplex boundary subtype, then use its fixed radial
sphere coordinates. This map never depends on an approximation tolerance. -/
def tetrahedronSphereHomeomorph : tetrahedronBoundary.space ≃ₜ StandardSphere := by
  let β : stdSimplexBoundary 3 ≃ₜ DifferentialGeometry.Simplex.boundary (Fin 4) :=
    { toFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
      invFun := fun z => ⟨z.1.1, ⟨z.1.2, z.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun :=
        (continuous_subtype_val.subtype_mk fun z => z.2.1).subtype_mk fun z => z.2.2
      continuous_invFun :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk
          fun z => ⟨z.1.2, z.2⟩ }
  have hspace : tetrahedronBoundary.space = stdSimplexBoundary 3 :=
    simplexBoundary_stdVertices_space 2
  exact ((Homeomorph.setCongr hspace).trans β).trans
    (DifferentialGeometry.Simplex.stdSimplexNormedBoundarySphereHomeomorph
      (EuclideanSpace.equiv (Fin 3) ℝ).symm)

/-- A fixed ambient representative of the actual original boundary map on
this polyhedral model. Only its values on tetrahedronBoundary.space are used. -/
def originalBoundaryOnModel (x : V) : Space3 := by
  classical
  exact if hx : x ∈ tetrahedronBoundary.space then
    boundaryEmbedding (tetrahedronSphereHomeomorph ⟨x, hx⟩) else 0

theorem originalBoundaryOnModel_apply (x : tetrahedronBoundary.space) :
    originalBoundaryOnModel x.val = boundaryEmbedding (tetrahedronSphereHomeomorph x) := by
  simp only [originalBoundaryOnModel, dif_pos x.property]

theorem originalBoundaryOnModel_continuous :
    ContinuousOn originalBoundaryOnModel tetrahedronBoundary.space := by
  apply continuousOn_iff_continuous_restrict.mpr
  exact (boundaryEmbedding.continuous.comp tetrahedronSphereHomeomorph.continuous).congr
    (fun x => (originalBoundaryOnModel_apply x).symm)

/-- Restriction of the same fixed sphere coordinates to any source carrier. -/
def sphereParameterOn (K : Geometry.SimplicialComplex ℝ V)
    (hK : K.space ⊆ tetrahedronBoundary.space) : C(K.space, StandardSphere) where
  toFun x := tetrahedronSphereHomeomorph ⟨x.val, hK x.property⟩
  continuous_toFun := tetrahedronSphereHomeomorph.continuous.comp
    (continuous_subtype_val.subtype_mk fun x => hK x.property)

theorem originalBoundaryOnModel_parameter (K : Geometry.SimplicialComplex ℝ V)
    (hK : K.space ⊆ tetrahedronBoundary.space) (x : K.space) :
    originalBoundaryOnModel x.val = boundaryEmbedding (sphereParameterOn K hK x) :=
  originalBoundaryOnModel_apply ⟨x.val, hK x.property⟩

/-- A full two-dimensional fine source subdivision and its ACTUAL embedded
one-skeleton in original Inside. The graph is pointwise close using fixed
original sphere parameters and is epsilon-dense along the ENTIRE original
boundary. Original-image oscillation is small on every full source face. -/
theorem original_fine_sphere_graph {ε : ℝ} (hε : 0 < ε) :
    ∃ (R : Geometry.SimplicialComplex ℝ V),
      IsSubdivision R tetrahedronBoundary ∧ R.faces.Finite ∧
      (∀ s ∈ R.faces, s.card ≤ 3) ∧
      ∃ g : V → Space3,
        IsPLHomeomorphOn g (oneSkeleton R).space (g '' (oneSkeleton R).space) ∧
        MapsTo g (oneSkeleton R).space euclideanInside ∧
        (∀ x ∈ (oneSkeleton R).space,
          dist (g x) (originalBoundaryOnModel x) < ε) ∧
        (∀ s ∈ R.faces, ∀ x ∈ convexHull ℝ (s : Set V),
          ∀ y ∈ convexHull ℝ (s : Set V),
            dist (originalBoundaryOnModel x) (originalBoundaryOnModel y) < ε) ∧
        ∀ q : StandardSphere, ∃ x ∈ (oneSkeleton R).space,
          dist (boundaryEmbedding q) (g x) < ε := by
  classical
  have hcompact : IsCompact tetrahedronBoundary.space :=
    (isPolyhedron_space tetrahedronBoundary).isCompact
  have huc : UniformContinuousOn originalBoundaryOnModel tetrahedronBoundary.space :=
    hcompact.uniformContinuousOn_of_continuous originalBoundaryOnModel_continuous
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.uniformContinuousOn_iff.mp huc (ε / 4) (by positivity)
  obtain ⟨R, hR, hRfin, hRdim, hRmesh⟩ :=
    exists_isSubdivision_diam_lt tetrahedronBoundary (N := 2)
      (fun _ hs => tetrahedronBoundary_face_card hs) hδ
  letI : Finite R.faces := hRfin.to_subtype
  letI : Finite (oneSkeleton R).faces := (oneSkeleton_faces_finite R hRfin).to_subtype
  have hRsource : R.space ⊆ tetrahedronBoundary.space := hR.space_eq.subset
  have hGsource : (oneSkeleton R).space ⊆ tetrahedronBoundary.space :=
    (oneSkeleton_space_subset R).trans hRsource
  have hosc (s : Finset V) (hs : s ∈ R.faces)
      (x : V) (hx : x ∈ convexHull ℝ (s : Set V))
      (y : V) (hy : y ∈ convexHull ℝ (s : Set V)) :
      dist (originalBoundaryOnModel x) (originalBoundaryOnModel y) < ε / 4 := by
    have hbounded : Bornology.IsBounded (convexHull ℝ (s : Set V)) :=
      isBounded_convexHull.mpr s.finite_toSet.isBounded
    exact hclose x (hRsource (R.convexHull_subset_space hs hx))
      y (hRsource (R.convexHull_subset_space hs hy))
      ((dist_le_diam_of_mem hbounded hx hy).trans_lt (hRmesh s hs))
  obtain ⟨g, hg, hgI, hgclose⟩ :=
    BingEmbeddedGraphApproximation.original_inside_parametrized_graph_embedding
      (oneSkeleton R) (fun _ hs => hs.2)
      (sphereParameterOn (oneSkeleton R) hGsource) (show 0 < ε / 4 by positivity)
  have hgc (x : V) (hx : x ∈ (oneSkeleton R).space) :
      dist (g x) (originalBoundaryOnModel x) < ε / 4 := by
    rw [originalBoundaryOnModel_parameter (oneSkeleton R) hGsource ⟨x, hx⟩]
    exact hgclose ⟨x, hx⟩
  refine ⟨R, hR, hRfin, hRdim, g, hg, hgI, ?_, ?_, ?_⟩
  · intro x hx
    linarith [hgc x hx]
  · intro s hs x hx y hy
    linarith [hosc s hs x hx y hy]
  · intro q
    let x : tetrahedronBoundary.space := tetrahedronSphereHomeomorph.symm q
    have hxR : x.val ∈ R.space := hR.space_eq.symm ▸ x.property
    obtain ⟨s, hs, hxs⟩ := R.mem_space_iff.mp hxR
    obtain ⟨v, hv⟩ := R.nonempty_of_mem_faces hs
    have hvG := face_vertex_mem_oneSkeleton R hs hv
    have hvh : v ∈ convexHull ℝ (s : Set V) := subset_convexHull ℝ _ hv
    have hbx : originalBoundaryOnModel x.val = boundaryEmbedding q := by
      rw [originalBoundaryOnModel_apply]
      simp only [x, Homeomorph.apply_symm_apply]
    have hc := hosc s hs x.val hxs v hvh
    rw [hbx] at hc
    have hgnear := hgc v hvG
    have ht := dist_triangle (boundaryEmbedding q) (originalBoundaryOnModel v) (g v)
    rw [dist_comm (originalBoundaryOnModel v) (g v)] at ht
    exact ⟨v, hvG, by linarith⟩

end RauzyN4.BingOriginalSphereGraph

end
end OriginBingOriginalSphereGraph

section OriginBingOriginalSingularSphere

/-!
A whole finite singular PL sphere in the literal original Inside.

The continuous side push is chosen BEFORE the entire two-dimensional source
complex is subdivided. A single vertex map and one simplicialMap then handle
all vertices, edges, and triangular faces. The full image stays in Inside.
Every individual face is embedded, and the full one-skeleton is embedded.
The same source coordinates are used for the pointwise original-boundary
estimate, the face-oscillation bound, and the boundary-density statement.

This does not assert global injectivity on the two-dimensional carrier.
It does not assert that a triangular face avoids the other graph edges.
Those are genuine remaining relative disk/intersection-removal obligations.
Prepared for supervisor compilation; NOT YET KERNEL VERIFIED.
-/

noncomputable section
open Set Topology Metric
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingOriginalSingularSphere

open R148ActualEuclideanBoundarySphere
open BingOriginalSphereGraph (oneSkeleton oneSkeleton_space_subset
  face_vertex_mem_oneSkeleton)

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

abbrev V := Fin 4 → ℝ
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A finite two-complex can be approximated inside an open set by one
piecewise affine map, injective on every face and on the whole one-skeleton.
All target subsets of at most four source vertices are affinely independent.
The subdivision and generic vertex positions are produced internally. -/
theorem exists_singular_PL_map_in_open
    (K : Geometry.SimplicialComplex ℝ V) [Finite K.faces]
    (hdim : ∀ s ∈ K.faces, s.card ≤ 3)
    (f : V → E3) (hf : ContinuousOn f K.space)
    {U : Set E3} (hU : IsOpen U) (hmap : MapsTo f K.space U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (R : Geometry.SimplicialComplex ℝ V),
      IsSubdivision R K ∧ R.faces.Finite ∧
      (∀ s ∈ R.faces, s.card ≤ 3) ∧
      ∃ φ : V → E3,
        IsPiecewiseAffineOn (simplicialMap R φ) R.space ∧
        MapsTo (simplicialMap R φ) R.space U ∧
        (∀ s : Finset V, (s : Set V) ⊆ R.vertices → s.card ≤ 4 →
          AffineIndependent ℝ (fun v : s => φ (v : V))) ∧
        (∀ s ∈ R.faces,
          InjOn (simplicialMap R φ) (convexHull ℝ (s : Set V))) ∧
        InjOn (simplicialMap R φ) (oneSkeleton R).space ∧
        (∀ x ∈ R.space, dist (simplicialMap R φ x) (f x) < ε) ∧
        ∀ s ∈ R.faces, ∀ x ∈ convexHull ℝ (s : Set V),
          ∀ y ∈ convexHull ℝ (s : Set V), dist (f x) (f y) < ε := by
  classical
  have hcompact : IsCompact K.space := (isPolyhedron_space K).isCompact
  have himage : IsCompact (f '' K.space) := hcompact.image_of_continuousOn hf
  obtain ⟨d, hd, hdU⟩ := himage.exists_cthickening_subset_open hU hmap.image_subset
  let η : ℝ := min ε d
  have hη : 0 < η := lt_min hε hd
  have hηε : η ≤ ε := min_le_left ε d
  have hηd : η ≤ d := min_le_right ε d
  have huc : UniformContinuousOn f K.space :=
    hcompact.uniformContinuousOn_of_continuous hf
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.uniformContinuousOn_iff.mp huc (η / 4) (by positivity)
  obtain ⟨R, hR, hRfin, hRdim, hRmesh⟩ :=
    exists_isSubdivision_diam_lt K (N := 2) hdim hδ
  letI : Finite R.faces := hRfin.to_subtype
  have hvertices : R.vertices.Finite :=
    Set.Finite.preimage Finset.singleton_injective.injOn (Set.toFinite R.faces)
  let W : Finset V := hvertices.toFinset
  have hfaces : ∀ s ∈ R.faces, (s : Set V) ⊆ R.vertices := by
    intro s hs v hv
    exact R.down_closed hs (Finset.singleton_subset_iff.mpr hv)
      (Finset.singleton_nonempty v)
  obtain ⟨φ, _, hφclose, hφind⟩ :=
    exists_small_affineIndependent_subsets W f (show 0 < η / 4 by positivity)
  have hsmall : ∀ s : Finset V, (s : Set V) ⊆ R.vertices → s.card ≤ 4 →
      AffineIndependent ℝ (fun v : s => φ (v : V)) := by
    intro s hs hcard
    apply hφind s
    · intro v hv
      exact hvertices.mem_toFinset.mpr (hs hv)
    · norm_num [E3] at ⊢
      exact hcard
  have hfaceinj : ∀ s ∈ R.faces,
      InjOn (simplicialMap R φ) (convexHull ℝ (s : Set V)) := by
    intro s hs
    apply injOn_simplicialMap_convexHull R φ hs
    exact hsmall s (hfaces s hs) ((hRdim s hs).trans (by norm_num))
  have hgraphinj : InjOn (simplicialMap R φ) (oneSkeleton R).space := by
    have hginj : InjOn (simplicialMap (oneSkeleton R) φ) (oneSkeleton R).space := by
      apply BingEmbeddedGraphApproximation.injOn_simplicialMap_of_pairwise_face_independent
      intro s hs t ht
      apply hsmall (s ∪ t)
      · intro v hv
        rcases Finset.mem_union.mp hv with hvs | hvt
        · exact hfaces s hs.1 hvs
        · exact hfaces t ht.1 hvt
      · have hcard := Finset.card_union_le s t
        have hsbound := hs.2
        have htbound := ht.2
        omega
    have heq : EqOn (simplicialMap R φ) (simplicialMap (oneSkeleton R) φ)
        (oneSkeleton R).space :=
      simplicialMap_eqOn_of_faces_subset R (oneSkeleton R) (fun _ hs => hs.1) φ
    intro x hx y hy hxy
    apply hginj hx hy
    rw [← heq hx, ← heq hy]
    exact hxy
  have hosc (s : Finset V) (hs : s ∈ R.faces)
      (x : V) (hx : x ∈ convexHull ℝ (s : Set V))
      (y : V) (hy : y ∈ convexHull ℝ (s : Set V)) :
      dist (f x) (f y) < η / 4 := by
    have hbdd : Bornology.IsBounded (convexHull ℝ (s : Set V)) :=
      isBounded_convexHull.mpr s.finite_toSet.isBounded
    exact hclose x (hR.space_eq ▸ R.convexHull_subset_space hs hx)
      y (hR.space_eq ▸ R.convexHull_subset_space hs hy)
      ((dist_le_diam_of_mem hbdd hx hy).trans_lt (hRmesh s hs))
  have happ (x : V) (hx : x ∈ R.space) :
      dist (simplicialMap R φ x) (f x) < η := by
    let s := carrierFace R x
    have hs : s ∈ R.faces := carrierFace_mem hx
    have hxs : x ∈ convexHull ℝ (s : Set V) := mem_convexHull_carrierFace hx
    have hnear : (s.image φ : Set E3) ⊆ ball (f x) (η / 2) := by
      intro z hz
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
      have hfv := hosc s hs v (subset_convexHull ℝ _ hv) x hxs
      have htri := dist_triangle (φ v) (f v) (f x)
      apply mem_ball.mpr
      linarith [hφclose v]
    have hconv : convexHull ℝ (s.image φ : Set E3) ⊆ ball (f x) (η / 2) :=
      convexHull_min hnear (convex_ball _ _)
    have hb := mem_ball.mp (hconv (simplicialMap_mem_convexHull_image R φ hs hxs))
    linarith
  have hinside : MapsTo (simplicialMap R φ) R.space U := by
    intro x hx
    exact hdU (mem_cthickening_of_dist_le _ _ d _
      ⟨x, hR.space_eq ▸ hx, rfl⟩ ((happ x hx).trans_le hηd).le)
  refine ⟨R, hR, hRfin, hRdim, φ, isPiecewiseAffineOn_simplicialMap R φ,
    hinside, hsmall, hfaceinj, hgraphinj, ?_, ?_⟩
  · intro x hx
    exact (happ x hx).trans_le hηε
  · intro s hs x hx y hy
    have hh := hosc s hs x hx y hy
    linarith

/-- The already constructed full tetrahedron-boundary source, with its
already constructed fixed sphere coordinates. -/
abbrev sourceComplex := BingSphereSidePush.standardSphereComplex
abbrev sourceCoordinates := BingSphereSidePush.standardSphereComplexHomeomorph

/-- The actual original boundary embedding in those fixed coordinates. -/
def originalBoundaryValue (x : V) : E3 := by
  classical
  exact if hx : x ∈ sourceComplex.space then
    boundaryEmbedding (sourceCoordinates ⟨x, hx⟩) else 0

theorem originalBoundaryValue_apply (x : sourceComplex.space) :
    originalBoundaryValue x.val = boundaryEmbedding (sourceCoordinates x) := by
  simp only [originalBoundaryValue, dif_pos x.property]

/-- An actual finite singular PL sphere in original Inside. It uses the
whole source sphere, one common triangulation, and one common vertex map.
No side push, fine source triangulation, generic target vertices, or graph
embedding is assumed. Even the full-boundary graph density is produced.

The conclusion deliberately leaves intersections between different faces
and between a face and nonincident graph edges unresolved. -/
theorem original_inside_singular_sphere {ε : ℝ} (hε : 0 < ε) :
    ∃ (R : Geometry.SimplicialComplex ℝ V),
      IsSubdivision R sourceComplex ∧ R.faces.Finite ∧
      (∀ s ∈ R.faces, s.card ≤ 3) ∧
      ∃ φ : V → E3,
        IsPiecewiseAffineOn (simplicialMap R φ) R.space ∧
        MapsTo (simplicialMap R φ) R.space euclideanInside ∧
        (∀ s : Finset V, (s : Set V) ⊆ R.vertices → s.card ≤ 4 →
          AffineIndependent ℝ (fun v : s => φ (v : V))) ∧
        (∀ s ∈ R.faces,
          InjOn (simplicialMap R φ) (convexHull ℝ (s : Set V))) ∧
        InjOn (simplicialMap R φ) (oneSkeleton R).space ∧
        (∀ x ∈ R.space,
          dist (simplicialMap R φ x) (originalBoundaryValue x) < ε) ∧
        (∀ s ∈ R.faces, ∀ x ∈ convexHull ℝ (s : Set V),
          ∀ y ∈ convexHull ℝ (s : Set V),
            dist (originalBoundaryValue x) (originalBoundaryValue y) < ε) ∧
        (∀ q : StandardSphere, ∃ x ∈ (oneSkeleton R).space,
          dist (boundaryEmbedding q) (simplicialMap R φ x) < ε) ∧
        ∀ x ∈ R.space, ∀ y ∈ R.space,
          simplicialMap R φ x = simplicialMap R φ y →
            dist (originalBoundaryValue x) (originalBoundaryValue y) < 2 * ε := by
  classical
  letI : Finite sourceComplex.faces :=
    (simplexBoundary_faces_finite (stdVertices 2) (stdVertices_affineIndependent 2)).to_subtype
  obtain ⟨a, ha⟩ := euclideanInside_isConnected.nonempty
  have ha' : a ∈ (range boundaryEmbedding)ᶜ :=
    boundaryEmbedding_range.symm ▸ actualComplementPair.left_subset_compl ha
  have hcomponent : connectedComponentIn (range boundaryEmbedding)ᶜ a = euclideanInside := by
    rw [boundaryEmbedding_range, connectedComponentIn_eq_inside ha]
  obtain ⟨F, hFI, hFe⟩ :=
    BingSphereSidePush.exists_sphere_map_into_component
      boundaryEmbedding boundaryEmbedding_isClosedEmbedding.isEmbedding a ha'
      OriginalComplementOneULCCertified.boundary_embedding_small_circle_filling
      (show 0 < ε / 4 by positivity)
  let f : V → E3 := fun x =>
    if hx : x ∈ sourceComplex.space then F (sourceCoordinates ⟨x, hx⟩) else 0
  have hfvalue (x : sourceComplex.space) :
      f x.val = F (sourceCoordinates x) := by
    simp only [f, dif_pos x.property]
  have hf : ContinuousOn f sourceComplex.space := by
    apply continuousOn_iff_continuous_restrict.mpr
    exact (F.continuous.comp sourceCoordinates.continuous).congr
      (fun x => (hfvalue x).symm)
  have hfI : MapsTo f sourceComplex.space euclideanInside := by
    intro x hx
    rw [hfvalue ⟨x, hx⟩]
    exact hcomponent ▸ hFI (mem_range_self (sourceCoordinates ⟨x, hx⟩))
  have hside (x : V) (hx : x ∈ sourceComplex.space) :
      dist (f x) (originalBoundaryValue x) < ε / 4 := by
    rw [hfvalue ⟨x, hx⟩, originalBoundaryValue_apply ⟨x, hx⟩]
    exact hFe (sourceCoordinates ⟨x, hx⟩)
  obtain ⟨R, hR, hRfin, hRdim, φ, hpl, hgI, hsmall, hfaceinj, hgraphinj,
      hgclose, hosc⟩ :=
    exists_singular_PL_map_in_open sourceComplex
      BingSphereSidePush.standardSphereComplex_card_le f hf euclideanInside_isOpen hfI
      (show 0 < ε / 4 by positivity)
  have hactual (x : V) (hx : x ∈ R.space) :
      dist (simplicialMap R φ x) (originalBoundaryValue x) < ε := by
    have hc := hgclose x hx
    have hs := hside x (hR.space_eq ▸ hx)
    have ht := dist_triangle (simplicialMap R φ x) (f x) (originalBoundaryValue x)
    linarith
  refine ⟨R, hR, hRfin, hRdim, φ, hpl, hgI, hsmall, hfaceinj, hgraphinj,
    hactual, ?_, ?_, ?_⟩
  · intro s hs x hx y hy
    have hxf := hside x (hR.space_eq ▸ R.convexHull_subset_space hs hx)
    have hyf := hside y (hR.space_eq ▸ R.convexHull_subset_space hs hy)
    have hfosc := hosc s hs x hx y hy
    have ht₁ := dist_triangle (originalBoundaryValue x) (f x) (f y)
    have ht₂ := dist_triangle (originalBoundaryValue x) (f y) (originalBoundaryValue y)
    rw [dist_comm (originalBoundaryValue x) (f x)] at ht₁
    linarith
  · intro q
    let x : sourceComplex.space := sourceCoordinates.symm q
    have hxR : x.val ∈ R.space := hR.space_eq.symm ▸ x.property
    obtain ⟨s, hs, hxs⟩ := R.mem_space_iff.mp hxR
    obtain ⟨v, hv⟩ := R.nonempty_of_mem_faces hs
    have hvG := face_vertex_mem_oneSkeleton R hs hv
    have hvR := oneSkeleton_space_subset R hvG
    have hvh : v ∈ convexHull ℝ (s : Set V) := subset_convexHull ℝ _ hv
    have hbx : originalBoundaryValue x.val = boundaryEmbedding q := by
      rw [originalBoundaryValue_apply]
      simp only [x, Homeomorph.apply_symm_apply]
    have hxf := hside x.val x.property
    rw [hbx] at hxf
    have hfosc := hosc s hs x.val hxs v hvh
    have hgnear := hgclose v hvR
    have ht₁ := dist_triangle (boundaryEmbedding q) (f x.val) (f v)
    have ht₂ := dist_triangle (boundaryEmbedding q) (f v) (simplicialMap R φ v)
    rw [dist_comm (boundaryEmbedding q) (f x.val)] at ht₁
    rw [dist_comm (f v) (simplicialMap R φ v)] at ht₂
    exact ⟨v, hvG, by linarith⟩
  · intro x hx y hy hxy
    have hxclose : dist (originalBoundaryValue x) (simplicialMap R φ x) < ε := by
      simpa only [dist_comm] using hactual x hx
    have hyclose : dist (simplicialMap R φ x) (originalBoundaryValue y) < ε := by
      rw [hxy]
      exact hactual y hy
    calc
      dist (originalBoundaryValue x) (originalBoundaryValue y) ≤
          dist (originalBoundaryValue x) (simplicialMap R φ x) +
            dist (simplicialMap R φ x) (originalBoundaryValue y) := dist_triangle _ _ _
      _ < ε + ε := add_lt_add hxclose hyclose
      _ = 2 * ε := by ring

end RauzyN4.BingOriginalSingularSphere

end
end OriginBingOriginalSingularSphere

section OriginBingLocalDiskNeighborhoodKernel

/-!
Local disk version of the paid whole-sphere side-neighborhood kernel.

The input is an actual embedded closed parameter disk in the original
sphere.  Its ambient retraction is produced by Tietze and a radial clamp.
The actual sphere side push and the paid controlled-loop annulus then
produce one neighborhood before all loops and all basepoints.  No side
map, retraction, filling, or fundamental-group kernel is an input.

This is a candidate for independent compilation.  It does not claim the
closed-side decomposition or the resulting PL ball has been formalized.
-/

noncomputable section
open Set Topology Metric
open DifferentialGeometry.Topology
open scoped ContinuousMap unitInterval

namespace RauzyN4.BingLocalDiskNeighborhoodKernel

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

abbrev Space3 := EuclideanSpace ℝ (Fin 3)
abbrev Space2 := EuclideanSpace ℝ (Fin 2)
abbrev SourceSphere := ↥(Metric.sphere (0 : Space3) 1)
abbrev SourceDisk := ↥(Metric.closedBall (0 : Space2) 1)

/-- A concrete continuous retraction of the plane onto its unit disk. -/
def diskClamp : C(Space2, SourceDisk) where
  toFun x := ⟨(max (1 : ℝ) ‖x‖)⁻¹ • x, by
    have hm : 0 < max (1 : ℝ) ‖x‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    apply mem_closedBall.mpr
    rw [dist_zero_right]
    calc
      ‖(max (1 : ℝ) ‖x‖)⁻¹ • x‖ = (max (1 : ℝ) ‖x‖)⁻¹ * ‖x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm)]
      _ ≤ (max (1 : ℝ) ‖x‖)⁻¹ * max (1 : ℝ) ‖x‖ :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (inv_nonneg.mpr hm.le)
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hm)⟩
  continuous_toFun := by
    have hm : ∀ x : Space2, max (1 : ℝ) ‖x‖ ≠ 0 := by
      intro x
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    exact (((continuous_const.max continuous_norm).inv₀ hm).smul
      continuous_id).subtype_mk _

theorem diskClamp_apply (x : SourceDisk) : diskClamp (x : Space2) = x := by
  apply Subtype.ext
  have hx : ‖(x : Space2)‖ ≤ 1 := by
    simpa only [mem_closedBall, dist_zero_right] using x.property
  change (max (1 : ℝ) ‖(x : Space2)‖)⁻¹ • (x : Space2) = (x : Space2)
  rw [max_eq_left hx, inv_one, one_smul]

/-- The disk's absolute-extension property is paid, not assumed. -/
theorem sourceDisk_tietze : TietzeExtension SourceDisk := by
  letI : TietzeExtension Space2 :=
    TietzeExtension.of_homeo (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ))
  let j : C(SourceDisk, Space2) := ⟨Subtype.val, continuous_subtype_val⟩
  apply TietzeExtension.of_retract j diskClamp
  apply ContinuousMap.ext
  intro x
  exact diskClamp_apply x

private theorem sourceDisk_loop_nullhomotopic (gamma : C(loopCircle, SourceDisk)) :
    gamma.Nullhomotopic := by
  letI : ContractibleSpace SourceDisk :=
    (convex_closedBall (0 : Space2) 1).contractibleSpace ⟨0, by simp⟩
  letI : SimplyConnectedSpace SourceDisk := inferInstance
  let p := circleToPath (⟨gamma, rfl⟩ : basedCircleLoop (gamma 0))
  have hp : p.Homotopic (Path.refl (gamma 0)) :=
    SimplyConnectedSpace.paths_homotopic _ _
  have heq : pathToCircle p = gamma :=
    congrArg Subtype.val ((basedPathCircleHomeomorph (gamma 0)).apply_symm_apply
      (⟨gamma, rfl⟩ : basedCircleLoop (gamma 0)))
  have hn := (pathToCircle_nullhomotopic_iff p).mpr hp
  rwa [heq] at hn

/-- Every embedded original parameter disk has one ambient neighborhood
whose loops in the specified actual open side die in any prescribed
larger neighborhood of that disk.  The neighborhood precedes the loop. -/
theorem exists_neighborhood_all_side_loops_nullhomotopic
    (e : C(SourceSphere, Space3)) (he : IsEmbedding e)
    (a : Space3) (ha : a ∈ (range e)ᶜ)
    (hfill : BingCircleControl.SmallCircleFilling (range e)ᶜ)
    (p : C(SourceDisk, SourceSphere)) (hp : IsEmbedding p)
    {W : Set Space3} (hWo : IsOpen W) (hDW : range (e.comp p) ⊆ W) :
    ∃ (V : Set Space3) (hVW : V ⊆ W), IsOpen V ∧ range (e.comp p) ⊆ V ∧
      ∀ gamma : C(loopCircle, ↥(connectedComponentIn (range e)ᶜ a ∩ V)),
        ((BingSideNeighborhoodKernel.interInclusion
          (connectedComponentIn (range e)ᶜ a) hVW).comp gamma).Nullhomotopic := by
  letI : Nonempty SourceDisk := ⟨⟨0, by simp⟩⟩
  letI : TietzeExtension SourceDisk := sourceDisk_tietze
  let d : C(SourceDisk, Space3) := e.comp p
  have hd : IsClosedEmbedding d :=
    d.continuous.isClosedEmbedding (he.injective.comp hp.injective)
  obtain ⟨r, hr⟩ := (ContinuousMap.id SourceDisk).exists_extension' hd
  have hrd (q : SourceDisk) : r (d q) = q := congrFun hr q
  let U := connectedComponentIn (range e)ᶜ a
  have hDcompact : IsCompact (range d) := isCompact_range d.continuous
  obtain ⟨rho, hrho, hbuffer⟩ := hDcompact.exists_thickening_subset_open hWo hDW
  obtain ⟨R, hDR⟩ := hDcompact.isBounded.subset_ball (0 : Space3)
  let K : Set Space3 := closedBall (0 : Space3) R
  have hK : IsCompact K := isCompact_closedBall _ _
  have hpaths : ∀ eta : ℝ, 0 < eta →
      ∃ delta : ℝ, 0 < delta ∧ delta ≤ eta ∧
        ∀ z ∈ K, ∀ x y : Space3,
          x ∈ U ∩ ball z delta → y ∈ U ∩ ball z delta →
            JoinedIn (U ∩ ball z eta) x y := by
    intro eta heta
    obtain ⟨delta, hdelt, hde, hj⟩ :=
      BingEuclideanSphereChart.exists_uniform_small_component_paths_near_compact
        e he K hK heta
    refine ⟨delta, hdelt, hde, ?_⟩
    intro z hz x y hx hy
    obtain ⟨q, hq⟩ := hj z hz a x y ⟨hx.2, hx.1⟩ ⟨hy.2, hy.1⟩
    exact ⟨q, fun t => ⟨(hq t).2, (hq t).1⟩⟩
  have hfillU : BingCircleControl.SmallCircleFilling U :=
    BingCircleControl.component_small_circle_filling hfill a
  obtain ⟨delta, hdelt, _hde, hannulus⟩ :=
    BingControlledLoopAnnulus.exists_uniform_close_loop_homotopy hpaths hfillU
      (half_pos hrho)
  let eta := min (delta / 2) (rho / 2)
  have heta : 0 < eta := lt_min (half_pos hdelt) (half_pos hrho)
  obtain ⟨F, hFU, hFclose⟩ :=
    BingSphereSidePush.exists_sphere_map_into_component e he a ha hfill heta
  have hFpW (q : SourceDisk) : F (p q) ∈ U ∩ W := by
    refine ⟨hFU ⟨p q, rfl⟩, hbuffer ?_⟩
    apply mem_thickening_iff.mpr
    refine ⟨d q, ⟨q, rfl⟩, ?_⟩
    have hnear := (hFclose (p q)).trans_le (min_le_right (delta / 2) (rho / 2))
    change dist (F (p q)) (e (p q)) < rho
    linarith
  let V : Set Space3 := (ball (0 : Space3) R ∩ thickening (rho / 2) (range d)) ∩
    {x | dist (d (r x)) x < delta / 2}
  have hVo : IsOpen V := (isOpen_ball.inter isOpen_thickening).inter
    (isOpen_lt ((d.continuous.comp r.continuous).dist continuous_id) continuous_const)
  have hDV : range d ⊆ V := by
    rintro x ⟨q, rfl⟩
    refine ⟨⟨hDR ⟨q, rfl⟩,
      self_subset_thickening (half_pos hrho) (range d) ⟨q, rfl⟩⟩, ?_⟩
    change dist (d (r (d q))) (d q) < delta / 2
    rw [hrd q, dist_self]
    exact half_pos hdelt
  have hVW : V ⊆ W := by
    intro x hx
    exact hbuffer (thickening_mono (by linarith : rho / 2 ≤ rho) (range d) hx.1.2)
  refine ⟨V, hVW, hVo, hDV, ?_⟩
  intro gamma
  let gamma0 : C(loopCircle, Space3) :=
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(U ∩ V), Space3)).comp gamma
  let mu : C(loopCircle, SourceDisk) := r.comp gamma0
  let gamma1 : C(loopCircle, Space3) := F.comp (p.comp mu)
  have hgamma0 : range gamma0 ⊆ U ∩ K := by
    rintro y ⟨z, rfl⟩
    exact ⟨(gamma z).property.1,
      ball_subset_closedBall (gamma z).property.2.1.1⟩
  have hgamma1 : range gamma1 ⊆ U := by
    rintro y ⟨z, rfl⟩
    exact hFU ⟨p (mu z), rfl⟩
  have hnear : ∀ z, dist (gamma0 z) (gamma1 z) < delta := by
    intro z
    have hfirst : dist (gamma0 z) (d (mu z)) < delta / 2 := by
      rw [dist_comm]
      exact (gamma z).property.2.2
    have hsecond : dist (d (mu z)) (gamma1 z) < delta / 2 := by
      rw [dist_comm]
      exact (hFclose (p (mu z))).trans_le (min_le_left _ _)
    have ht := dist_triangle (gamma0 z) (d (mu z)) (gamma1 z)
    linarith
  obtain ⟨H, hH⟩ := hannulus gamma0 gamma1 hgamma0 hgamma1 hnear
  have hHT : ∀ z : unitInterval × loopCircle, H z ∈ U ∩ W := by
    intro z
    refine ⟨(hH z).1, hbuffer ?_⟩
    obtain ⟨y, hy, hHy⟩ := mem_thickening_iff.mp (hH z).2
    obtain ⟨theta, rfl⟩ := hy
    obtain ⟨s, hs, hys⟩ := mem_thickening_iff.mp (gamma theta).property.2.1.2
    apply mem_thickening_iff.mpr
    refine ⟨s, hs, ?_⟩
    change dist (gamma0 theta) s < rho / 2 at hys
    have ht := dist_triangle (H z) (gamma0 theta) s
    linarith
  let G : C(SourceDisk, ↥(U ∩ W)) :=
    ⟨fun q => ⟨F (p q), hFpW q⟩, (F.continuous.comp p.continuous).subtype_mk _⟩
  let H' : ((BingSideNeighborhoodKernel.interInclusion U hVW).comp gamma).Homotopy
      (G.comp mu) :=
    { toFun := fun z => ⟨H z, hHT z⟩
      continuous_toFun := H.continuous.subtype_mk _
      map_zero_left := fun z => Subtype.ext (H.apply_zero z)
      map_one_left := fun z => Subtype.ext (H.apply_one z) }
  obtain ⟨q, hq⟩ := (sourceDisk_loop_nullhomotopic mu).comp_right G
  exact ⟨q, (show ((BingSideNeighborhoodKernel.interInclusion U hVW).comp gamma).Homotopic
    (G.comp mu) from ⟨H'⟩).trans hq⟩

/-- The same chosen neighborhood works for every actual based group. -/
theorem exists_neighborhood_side_fundamentalGroup_map_eq_one
    (e : C(SourceSphere, Space3)) (he : IsEmbedding e)
    (a : Space3) (ha : a ∈ (range e)ᶜ)
    (hfill : BingCircleControl.SmallCircleFilling (range e)ᶜ)
    (p : C(SourceDisk, SourceSphere)) (hp : IsEmbedding p)
    {W : Set Space3} (hWo : IsOpen W) (hDW : range (e.comp p) ⊆ W) :
    ∃ (V : Set Space3) (hVW : V ⊆ W), IsOpen V ∧ range (e.comp p) ⊆ V ∧
      ∀ x : ↥(connectedComponentIn (range e)ᶜ a ∩ V),
        ∀ g : FundamentalGroup ↥(connectedComponentIn (range e)ᶜ a ∩ V) x,
          FundamentalGroup.map
            (BingSideNeighborhoodKernel.interInclusion
              (connectedComponentIn (range e)ᶜ a) hVW) x g = 1 := by
  obtain ⟨V, hVW, hVo, hDV, hloops⟩ :=
    exists_neighborhood_all_side_loops_nullhomotopic e he a ha hfill p hp hWo hDW
  refine ⟨V, hVW, hVo, hDV, ?_⟩
  intro x g
  let i := BingSideNeighborhoodKernel.interInclusion
    (connectedComponentIn (range e)ᶜ a) hVW
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  apply Path.Homotopic.Quotient.eq.mpr
  apply (pathToCircle_nullhomotopic_iff (q.map i.continuous)).mp
  rw [pathToCircle_natural]
  exact hloops (pathToCircle q)

end RauzyN4.BingLocalDiskNeighborhoodKernel

end
end OriginBingLocalDiskNeighborhoodKernel

section OriginBingClosedSideLoopKernel

/-!
Actual closed-side loops are approximated in the open side by the paid
finite relative push, applied to one fixed triangular model of the circle.
The source circle parameter is retained exactly.  Compact clearance then
produces a straight ambient homotopy avoiding any specified closed core.

Prepared for independent compilation; no final PL ball assertion is made.
-/

noncomputable section
open Set Topology Metric
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap unitInterval

namespace RauzyN4.BingClosedSideLoopKernel

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

abbrev Space3 := EuclideanSpace ℝ (Fin 3)
abbrev SourceSphere := ↥(Metric.sphere (0 : Space3) 1)
private abbrev TriangleCoordinates := Fin 3 → ℝ

private def triangleBoundary : Geometry.SimplicialComplex ℝ TriangleCoordinates :=
  simplexBoundary (stdVertices 1) (stdVertices_affineIndependent 1)

private instance : Finite triangleBoundary.faces :=
  (simplexBoundary_faces_finite _ _).to_subtype

private theorem triangle_face_card {s : Finset TriangleCoordinates}
    (hs : s ∈ triangleBoundary.faces) : s.card ≤ 3 := by
  change s ⊆ stdVertices 1 ∧ s.Nonempty ∧ s ≠ stdVertices 1 at hs
  have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs.1, hs.2.2⟩)
  rw [card_stdVertices] at hlt
  omega

private def complexCoordinates : (Fin 2 → ℝ) ≃L[ℝ] ℂ :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Complex.finrank_real_complex])

/-- A fixed source identification, independent of the loop and tolerance. -/
private def triangleCircleHomeomorph : triangleBoundary.space ≃ₜ loopCircle := by
  let β : stdSimplexBoundary 2 ≃ₜ DifferentialGeometry.Simplex.boundary (Fin 3) :=
    { toFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
      invFun := fun z => ⟨z.1.1, ⟨z.1.2, z.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun :=
        (continuous_subtype_val.subtype_mk fun z => z.2.1).subtype_mk fun z => z.2.2
      continuous_invFun :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk
          fun z => ⟨z.1.2, z.2⟩ }
  have hspace : triangleBoundary.space = stdSimplexBoundary 2 :=
    simplexBoundary_stdVertices_space 1
  exact (((Homeomorph.setCongr hspace).trans β).trans
    (BingSimplexNormedBall.stdSimplexNormedBoundarySphereHomeomorph complexCoordinates)).trans
      PathDisk.circleParameter

/-- Every actual loop in the closed side has an arbitrarily close
same-parameter continuous loop in the actual open side. -/
theorem exists_close_open_side_loop
    (e : C(SourceSphere, Space3)) (he : IsEmbedding e) (a : Space3)
    (hfill : BingCircleControl.SmallCircleFilling (range e)ᶜ)
    (gamma : C(loopCircle, Space3))
    (hgamma : range gamma ⊆ closure (connectedComponentIn (range e)ᶜ a))
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ F : C(loopCircle, Space3), range F ⊆ connectedComponentIn (range e)ᶜ a ∧
      ∀ z, dist (F z) (gamma z) < epsilon := by
  classical
  let g : TriangleCoordinates → Space3 := fun x =>
    if hx : x ∈ triangleBoundary.space then
      gamma (triangleCircleHomeomorph ⟨x, hx⟩) else 0
  have heq (x : triangleBoundary.space) :
      g x.val = gamma (triangleCircleHomeomorph x) := by
    simp only [g, dif_pos x.property]
  have hg : ContinuousOn g triangleBoundary.space := by
    apply continuousOn_iff_continuous_restrict.mpr
    have h := gamma.continuous.comp triangleCircleHomeomorph.continuous
    exact h.congr fun x => (heq x).symm
  have hgcl : MapsTo g triangleBoundary.space
      (closure (connectedComponentIn (range e)ᶜ a)) := by
    intro x hx
    rw [heq ⟨x, hx⟩]
    exact hgamma (mem_range_self _)
  obtain ⟨G, hGU, _hfix, hnear⟩ :=
    BingFiniteRelativePush.sphere_component_relative_push_of_closed_fixed_set
      e he a hfill triangleBoundary (fun _ hs => triangle_face_card hs) g hg hgcl
      ∅ isClosed_empty (empty_subset _) (by intro x hx; exact False.elim hx) hepsilon
  let F := G.comp (triangleCircleHomeomorph.symm : C(loopCircle, triangleBoundary.space))
  refine ⟨F, ?_, ?_⟩
  · rintro x ⟨z, rfl⟩
    exact hGU (mem_range_self _)
  · intro z
    have h := hnear (triangleCircleHomeomorph.symm z)
    rw [heq] at h
    change dist (G (triangleCircleHomeomorph.symm z)) (gamma z) < epsilon
    simpa only [Homeomorph.apply_symm_apply] using h

/-- The approximation can be joined to the original loop inside any
prescribed ambient open neighborhood of its compact image. -/
theorem exists_open_side_loop_homotopy_in_open
    (e : C(SourceSphere, Space3)) (he : IsEmbedding e) (a : Space3)
    (hfill : BingCircleControl.SmallCircleFilling (range e)ᶜ)
    (gamma : C(loopCircle, Space3))
    (hgamma : range gamma ⊆ closure (connectedComponentIn (range e)ᶜ a))
    {O : Set Space3} (hOo : IsOpen O) (hgammaO : range gamma ⊆ O) :
    ∃ F : C(loopCircle, Space3), range F ⊆ connectedComponentIn (range e)ᶜ a ∩ O ∧
      ∃ H : gamma.Homotopy F, ∀ z, H z ∈ O := by
  obtain ⟨rho, hrho, hbuffer⟩ :=
    (isCompact_range gamma.continuous).exists_thickening_subset_open hOo hgammaO
  obtain ⟨F, hFU, hclose⟩ := exists_close_open_side_loop e he a hfill gamma hgamma hrho
  have hFO : range F ⊆ O := by
    rintro x ⟨z, rfl⟩
    exact hbuffer (mem_thickening_iff.mpr ⟨gamma z, mem_range_self z, hclose z⟩)
  let H : gamma.Homotopy F :=
    { toFun := fun z => (1 - (z.1 : ℝ)) • gamma z.2 + (z.1 : ℝ) • F z.2
      continuous_toFun := by fun_prop
      map_zero_left := by intro z; simp
      map_one_left := by intro z; simp }
  refine ⟨F, fun x hx => ⟨hFU hx, hFO hx⟩, H, ?_⟩
  intro z
  have hball : H z ∈ ball (gamma z.2) rho := by
    exact (convex_ball (gamma z.2) rho) (mem_ball_self hrho)
      (mem_ball.mpr (hclose z.2)) (sub_nonneg.mpr z.1.property.2)
      z.1.property.1 (by ring)
  exact hbuffer (mem_thickening_iff.mpr
    ⟨gamma z.2, mem_range_self z.2, mem_ball.mp hball⟩)

/-- Literal inclusion of a deleted closed-side neighborhood into the
deleted ambient target neighborhood. -/
def closedSideInclusion (U A : Set Space3) {N W : Set Space3} (hNW : N ⊆ W) :
    C(↥((closure U ∩ N) \ A), ↥(W \ A)) :=
  ⟨Set.inclusion (fun _ hx => ⟨hNW hx.1.2, hx.2⟩), continuous_inclusion _⟩

/-- Transfer the actual open-side kernel to all loops in the closed side
which avoid a closed subset of the original sphere.  The compact-clearance
radius may depend on the loop; N itself does not. -/
theorem closed_side_loop_nullhomotopic_of_open_side_kernel
    (e : C(SourceSphere, Space3)) (he : IsEmbedding e) (a : Space3)
    (hfill : BingCircleControl.SmallCircleFilling (range e)ᶜ)
    (A : Set Space3) (hAc : IsClosed A) (hAS : A ⊆ range e)
    {N W : Set Space3} (hNo : IsOpen N) (hNW : N ⊆ W)
    (hkernel : ∀ gamma : C(loopCircle, ↥(connectedComponentIn (range e)ᶜ a ∩ N)),
      ((BingSideNeighborhoodKernel.interInclusion
        (connectedComponentIn (range e)ᶜ a) hNW).comp gamma).Nullhomotopic)
    (gamma : C(loopCircle, ↥((closure (connectedComponentIn (range e)ᶜ a) ∩ N) \ A))) :
    ((closedSideInclusion (connectedComponentIn (range e)ᶜ a) A hNW).comp gamma).Nullhomotopic := by
  let U := connectedComponentIn (range e)ᶜ a
  let gamma0 : C(loopCircle, Space3) :=
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥((closure U ∩ N) \ A), Space3)).comp gamma
  have hgamma0 : range gamma0 ⊆ closure U := by
    rintro x ⟨z, rfl⟩
    exact (gamma z).property.1.1
  have hgammaO : range gamma0 ⊆ N \ A := by
    rintro x ⟨z, rfl⟩
    exact ⟨(gamma z).property.1.2, (gamma z).property.2⟩
  obtain ⟨F, hFUO, H, hHO⟩ :=
    exists_open_side_loop_homotopy_in_open e he a hfill gamma0 hgamma0
      (hNo.sdiff hAc) hgammaO
  let gamma1 : C(loopCircle, ↥(U ∩ N)) :=
    ⟨fun z => ⟨F z, (hFUO (mem_range_self z)).1, (hFUO (mem_range_self z)).2.1⟩,
      F.continuous.subtype_mk _⟩
  let j : C(↥(U ∩ W), ↥(W \ A)) :=
    ⟨fun x => ⟨x.val, x.property.2, fun hx =>
      connectedComponentIn_subset (range e)ᶜ a x.property.1 (hAS hx)⟩,
      continuous_subtype_val.subtype_mk _⟩
  let H' : ((closedSideInclusion U A hNW).comp gamma).Homotopy
      (j.comp ((BingSideNeighborhoodKernel.interInclusion U hNW).comp gamma1)) :=
    { toFun := fun z => ⟨H z, hNW (hHO z).1, (hHO z).2⟩
      continuous_toFun := H.continuous.subtype_mk _
      map_zero_left := fun z => Subtype.ext (H.apply_zero z)
      map_one_left := fun z => Subtype.ext (H.apply_one z) }
  obtain ⟨q, hq⟩ := (hkernel gamma1).comp_right j
  exact ⟨q, (show ((closedSideInclusion U A hNW).comp gamma).Homotopic
    (j.comp ((BingSideNeighborhoodKernel.interInclusion U hNW).comp gamma1)) from ⟨H'⟩).trans hq⟩

/-- Actual local disk producer, now for closed-side loops avoiding a
closed original-sphere core. -/
theorem exists_neighborhood_all_deleted_closed_side_loops_nullhomotopic
    (e : C(SourceSphere, Space3)) (he : IsEmbedding e)
    (a : Space3) (ha : a ∈ (range e)ᶜ)
    (hfill : BingCircleControl.SmallCircleFilling (range e)ᶜ)
    (p : C(BingLocalDiskNeighborhoodKernel.SourceDisk, SourceSphere)) (hp : IsEmbedding p)
    (A : Set Space3) (hAc : IsClosed A) (hAS : A ⊆ range e)
    {W : Set Space3} (hWo : IsOpen W) (hDW : range (e.comp p) ⊆ W) :
    ∃ (N : Set Space3) (hNW : N ⊆ W), IsOpen N ∧ range (e.comp p) ⊆ N ∧
      ∀ gamma : C(loopCircle, ↥((closure (connectedComponentIn (range e)ᶜ a) ∩ N) \ A)),
        ((closedSideInclusion (connectedComponentIn (range e)ᶜ a) A hNW).comp gamma).Nullhomotopic := by
  obtain ⟨N, hNW, hNo, hDN, hkernel⟩ :=
    BingLocalDiskNeighborhoodKernel.exists_neighborhood_all_side_loops_nullhomotopic
      e he a ha hfill p hp hWo hDW
  exact ⟨N, hNW, hNo, hDN,
    closed_side_loop_nullhomotopic_of_open_side_kernel e he a hfill A hAc hAS hNo hNW hkernel⟩

end RauzyN4.BingClosedSideLoopKernel

end
end OriginBingClosedSideLoopKernel

section OriginBingCommonSideRetractionBridge

/-! Open neighborhoods of a path-connected patch on which the tracks of both
closed-side retractions are controlled. The neighborhood can narrow to zero
at its missing rim. No positive clearance of the entire patch is required. -/

noncomputable section
open Set Topology Metric Filter
open scoped ContinuousMap unitInterval

namespace RauzyN4.BingCommonSideRetractionBridge

set_option autoImplicit false
set_option Elab.async false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One open path-connected enlargement works for both maps. For the
application take `T = N \\ A` and `S = D \\ A`. -/
theorem exists_common_track_neighborhood
    {S T D₁ D₂ : Set E} (hS : IsPathConnected S)
    (hT : IsOpen T) (hST : S ⊆ T)
    (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂) (hS₁ : S ⊆ D₁) (hS₂ : S ⊆ D₂)
    (r₁ r₂ : E → E) (hc₁ : ContinuousOn r₁ D₁) (hc₂ : ContinuousOn r₂ D₂)
    (hf₁ : EqOn r₁ id S) (hf₂ : EqOn r₂ id S) :
    ∃ W₀ : Set E, IsOpen W₀ ∧ IsPathConnected W₀ ∧ S ⊆ W₀ ∧
      W₀ ⊆ (D₁ ∩ D₂) ∩ T ∧
      (∀ x ∈ W₀, segment ℝ x (r₁ x) ⊆ T) ∧
      (∀ x ∈ W₀, segment ℝ x (r₂ x) ⊆ T) := by
  let good : Set E := {x | x ∈ (D₁ ∩ D₂) ∩ T ∧
    segment ℝ x (r₁ x) ⊆ T ∧ segment ℝ x (r₂ x) ⊆ T}
  have hSgood : S ⊆ interior good := by
    intro z hz
    obtain ⟨d, hd, hb⟩ := Metric.isOpen_iff.mp hT z (hST hz)
    have hr₁ : ContinuousAt r₁ z := (hc₁ z (hS₁ hz)).continuousAt
      (hD₁.mem_nhds (hS₁ hz))
    have hr₂ : ContinuousAt r₂ z := (hc₂ z (hS₂ hz)).continuousAt
      (hD₂.mem_nhds (hS₂ hz))
    have h₁ : r₁ ⁻¹' ball z d ∈ 𝓝 z := hr₁.preimage_mem_nhds (by
      rw [show r₁ z = z from hf₁ hz]
      exact ball_mem_nhds z hd)
    have h₂ : r₂ ⁻¹' ball z d ∈ 𝓝 z := hr₂.preimage_mem_nhds (by
      rw [show r₂ z = z from hf₂ hz]
      exact ball_mem_nhds z hd)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hD₁.mem_nhds (hS₁ hz), hD₂.mem_nhds (hS₂ hz),
      ball_mem_nhds z hd, h₁, h₂] with x hx₁ hx₂ hx hx₁' hx₂'
    exact ⟨⟨⟨hx₁, hx₂⟩, hb hx⟩,
      ((convex_ball z d).segment_subset hx hx₁').trans hb,
      ((convex_ball z d).segment_subset hx hx₂').trans hb⟩
  obtain ⟨b, hb⟩ := hS.nonempty
  let W₀ := pathComponentIn (interior good) b
  have hWT : W₀ ⊆ good := pathComponentIn_subset.trans interior_subset
  refine ⟨W₀, isOpen_interior.pathComponentIn b,
    isPathConnected_pathComponentIn (hSgood hb),
    hS.subset_pathComponentIn hb hSgood, ?_, ?_, ?_⟩
  · exact fun _ hx => (hWT hx).1
  · exact fun _ hx => (hWT hx).2.1
  · exact fun _ hx => (hWT hx).2.2

/-- The two open sets contain the original complement neighborhood and
intersect precisely in the produced common region. They can also contain
patch points outside `V`. -/
theorem cover_by_sides_and_patch
    {V A S U₁ U₂ W₀ : Set E} (hV : IsOpen V) (h₁ : IsOpen U₁)
    (h₂ : IsOpen U₂) (hW : IsOpen W₀) (hdis : Disjoint U₁ U₂)
    (hsides : Sᶜ ⊆ U₁ ∪ U₂) (hcommon : (V \ A) ∩ S ⊆ W₀) :
    IsOpen ((V ∩ U₁) ∪ W₀) ∧ IsOpen ((V ∩ U₂) ∪ W₀) ∧
      V \ A ⊆ ((V ∩ U₁) ∪ W₀) ∪ ((V ∩ U₂) ∪ W₀) ∧
      ((V ∩ U₁) ∪ W₀) ∩ ((V ∩ U₂) ∪ W₀) = W₀ := by
  refine ⟨(hV.inter h₁).union hW, (hV.inter h₂).union hW, ?_, ?_⟩
  · intro x hx
    by_cases hxs : x ∈ S
    · exact Or.inl (Or.inr (hcommon ⟨hx, hxs⟩))
    · rcases hsides hxs with hu | hu
      · exact Or.inl (Or.inl ⟨hx.1, hu⟩)
      · exact Or.inr (Or.inl ⟨hx.1, hu⟩)
  · ext x
    constructor
    · rintro ⟨hL, hR⟩
      rcases hL with hL | hL
      · rcases hR with hR | hR
        · exact (disjoint_left.mp hdis hL.2 hR.2).elim
        · exact hR
      · exact hL
    · exact fun hx => ⟨Or.inr hx, Or.inr hx⟩

/-- On the part already in a fixed side each track is a singleton. -/
theorem tracks_on_enlarged_side
    {V U W₀ T : Set E} (r : E → E) (hV : V ∩ U ⊆ T)
    (hfix : EqOn r id U) (htracks : ∀ x ∈ W₀, segment ℝ x (r x) ⊆ T) :
    ∀ x ∈ (V ∩ U) ∪ W₀, segment ℝ x (r x) ⊆ T := by
  intro x hx
  rcases hx with hx | hx
  · rw [show r x = x from hfix hx.2, segment_same]
    exact singleton_subset_iff.mpr (hV hx)
  · exact htracks x hx

/-- A map into an enlarged side is freely homotopic, inside the specified
target, to its retracted map. This transports the known nullhomotopies of
maps from the closed side, with no fixed-basepoint assumption on the tracks. -/
theorem nullhomotopic_on_retracted_enlargement
    {Z : Type*} [TopologicalSpace Z] {X C₀ D T : Set E}
    (hXT : X ⊆ T) (hCT : C₀ ⊆ T) (hXD : X ⊆ D)
    (r : E → E) (hr : ContinuousOn r D) (hrC : MapsTo r X C₀)
    (htracks : ∀ x ∈ X, segment ℝ x (r x) ⊆ T)
    (hnull : ∀ g : C(Z, ↥C₀),
      ((⟨Set.inclusion hCT, continuous_inclusion hCT⟩ : C(↥C₀, ↥T)).comp g).Nullhomotopic)
    (g : C(Z, ↥X)) :
    ((⟨Set.inclusion hXT, continuous_inclusion hXT⟩ : C(↥X, ↥T)).comp g).Nullhomotopic := by
  let f : C(Z, E) := ⟨fun z => (g z : E), continuous_subtype_val.comp g.continuous⟩
  let d : C(Z, ↥D) := ⟨fun z => ⟨f z, hXD (g z).property⟩,
    f.continuous.subtype_mk _⟩
  let rD : C(↥D, E) := ⟨fun x => r x.val, continuousOn_iff_continuous_restrict.mp hr⟩
  let k : C(Z, E) := rD.comp d
  let q : C(Z, ↥C₀) := ⟨fun z => ⟨k z, hrC (g z).property⟩,
    k.continuous.subtype_mk _⟩
  let iX : C(↥X, ↥T) := ⟨Set.inclusion hXT, continuous_inclusion hXT⟩
  let iC : C(↥C₀, ↥T) := ⟨Set.inclusion hCT, continuous_inclusion hCT⟩
  let H : (iX.comp g).Homotopy (iC.comp q) :=
    { toFun := fun z =>
        ⟨(1 - (z.1 : ℝ)) • f z.2 + (z.1 : ℝ) • k z.2,
          htracks _ (g z.2).property
            ⟨1 - (z.1 : ℝ), (z.1 : ℝ), sub_nonneg.mpr z.1.property.2,
              z.1.property.1, by ring, rfl⟩⟩
      continuous_toFun := by
        have ht : Continuous (fun z : unitInterval × Z => (z.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        exact (((continuous_const.sub ht).smul (f.continuous.comp continuous_snd)).add
          (ht.smul (k.continuous.comp continuous_snd))).subtype_mk _
      map_zero_left := by
        intro z
        apply Subtype.ext
        change (1 - (0 : ℝ)) • f z + (0 : ℝ) • k z = f z
        simp
      map_one_left := by
        intro z
        apply Subtype.ext
        change (1 - (1 : ℝ)) • f z + (1 : ℝ) • k z = k z
        simp }
  obtain ⟨b, hb⟩ := hnull q
  exact ⟨b, (show (iX.comp g).Homotopic (iC.comp q) from ⟨H⟩).trans hb⟩

end RauzyN4.BingCommonSideRetractionBridge

end
end OriginBingCommonSideRetractionBridge

section OriginBingOpenCoverNullMap

/-!
Relative van Kampen for a zero map on fundamental groups.

Neither open cover member is assumed path connected. The overlap is path
connected. Every side loop has trivial image in the same target space.
Finite covered paths are reduced to a left path followed by a right tail;
an overlap connector removes a right tail whenever its endpoint returns to
the left. This proves the desired zero map at EVERY basepoint.

Prepared for supervisor compilation; NOT YET KERNEL VERIFIED.
-/

noncomputable section
open Set Topology
open DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.BingOpenCoverNullMap

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def subsetInclusion (U : Set X) : C(U, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

abbrev imageClass (f : C(X, Y)) {a b : X} (p : _root_.Path a b) :
    _root_.Path.Homotopic.Quotient (f a) (f b) :=
  _root_.Path.Homotopic.Quotient.mk (p.map f.continuous)

def LoopMapZero (f : C(X, Y)) (U : Set X) : Prop :=
  ∀ (x : X) (p : _root_.Path x x), range p ⊆ U →
    imageClass f p = _root_.Path.Homotopic.Quotient.refl (f x)

theorem imageClass_trans (f : C(X, Y)) {a b c : X}
    (p : _root_.Path a b) (q : _root_.Path b c) :
    imageClass f (p.trans q) = (imageClass f p).trans (imageClass f q) := by
  simp only [imageClass, _root_.Path.map_trans, _root_.Path.Homotopic.Quotient.mk_trans]

theorem imageClass_symm (f : C(X, Y)) {a b : X} (p : _root_.Path a b) :
    imageClass f p.symm = (imageClass f p).symm := by
  simp only [imageClass, ← _root_.Path.map_symm,
    _root_.Path.Homotopic.Quotient.mk_symm]

theorem imageClass_cast (f : C(X, Y)) {a b a' b' : X}
    (p : _root_.Path a b) (ha : a' = a) (hb : b' = b) :
    imageClass f (p.cast ha hb) =
      (imageClass f p).cast (congrArg f ha) (congrArg f hb) := by
  cases ha
  cases hb
  rfl

private theorem range_trans_subset {a b c : X} {U : Set X}
    (p : _root_.Path a b) (q : _root_.Path b c)
    (hp : range p ⊆ U) (hq : range q ⊆ U) : range (p.trans q) ⊆ U := by
  rw [_root_.Path.trans_range]
  exact union_subset hp hq

/-- Null images of loops imply equality of images of two side paths with
the same endpoints. Endpoints need not be a globally chosen basepoint. -/
theorem imageClass_eq_of_loopMapZero (f : C(X, Y)) (U : Set X)
    (hzero : LoopMapZero f U) {a b : X}
    (p q : _root_.Path a b) (hp : range p ⊆ U) (hq : range q ⊆ U) :
    imageClass f p = imageClass f q := by
  have hloop := hzero a (p.trans q.symm) (by
    rw [_root_.Path.trans_range, _root_.Path.symm_range]
    exact union_subset hp hq)
  have h := congrArg
    (fun r : _root_.Path.Homotopic.Quotient (f a) (f a) => r.trans (imageClass f q)) hloop
  simpa only [imageClass_trans, imageClass_symm,
    _root_.Path.Homotopic.Quotient.trans_assoc,
    _root_.Path.Homotopic.Quotient.symm_trans,
    _root_.Path.Homotopic.Quotient.trans_refl,
    _root_.Path.Homotopic.Quotient.refl_trans] using h

/-- A path beginning on the left has either a left representative or a left
representative followed by a single right tail. The equality is in Y. -/
private def ImageNormal (f : C(X, Y)) (U V : Set X) {a b : X}
    (p : _root_.Path a b) : Prop :=
  (∃ q : _root_.Path a b, range q ⊆ U ∧ imageClass f p = imageClass f q) ∨
  ∃ (z : X), z ∈ U ∩ V ∧
    ∃ (q : _root_.Path a z) (r : _root_.Path z b),
      range q ⊆ U ∧ range r ⊆ V ∧
      imageClass f p = (imageClass f q).trans (imageClass f r)

private theorem imageNormal_trans (f : C(X, Y)) (U V : Set X)
    (hinter : IsPathConnected (U ∩ V)) (hzeroV : LoopMapZero f V)
    {a b c : X} (p : _root_.Path a b) (r : _root_.Path b c)
    (hp : ImageNormal f U V p) (hr : range r ⊆ U ∨ range r ⊆ V) :
    ImageNormal f U V (p.trans r) := by
  rcases hp with ⟨q, hq, hpq⟩ | ⟨z, hz, q, t, hq, ht, hpqt⟩
  · rcases hr with hrU | hrV
    · exact Or.inl ⟨q.trans r, range_trans_subset q r hq hrU, by
        simp only [imageClass_trans, hpq]⟩
    · exact Or.inr ⟨b, ⟨hq q.target_mem_range, hrV r.source_mem_range⟩,
        q, r, hq, hrV, by rw [imageClass_trans, hpq]⟩
  · rcases hr with hrU | hrV
    · have hb : b ∈ U ∩ V := ⟨hrU r.source_mem_range, ht t.target_mem_range⟩
      let k : _root_.Path z b := (hinter.joinedIn z hz b hb).somePath
      have hk : range k ⊆ U ∩ V := by
        rintro _ ⟨s, rfl⟩
        exact (hinter.joinedIn z hz b hb).somePath_mem s
      have htk := imageClass_eq_of_loopMapZero f V hzeroV t k ht
        (fun _ h => (hk h).2)
      refine Or.inl ⟨(q.trans k).trans r,
        range_trans_subset (q.trans k) r
          (range_trans_subset q k hq (fun _ h => (hk h).1)) hrU, ?_⟩
      simp only [imageClass_trans, hpqt, htk,
        _root_.Path.Homotopic.Quotient.trans_assoc]
    · refine Or.inr ⟨z, hz, q, t.trans r, hq, range_trans_subset t r ht hrV, ?_⟩
      simp only [imageClass_trans, hpqt,
        _root_.Path.Homotopic.Quotient.trans_assoc]

private theorem imageNormal_concat (f : C(X, Y)) (U V : Set X)
    (hinter : IsPathConnected (U ∩ V)) (hzeroV : LoopMapZero f V)
    {n : ℕ} (a : Fin (n + 1) → X)
    (p : ∀ i : Fin n, _root_.Path (a i.castSucc) (a i.succ))
    (ha : a 0 ∈ U) (hp : ∀ i, range (p i) ⊆ U ∨ range (p i) ⊆ V) :
    ImageNormal f U V (_root_.Path.concat a p) := by
  induction n with
  | zero =>
      rw [_root_.Path.concat_zero]
      refine Or.inl ⟨_root_.Path.refl (a 0), ?_, rfl⟩
      rintro _ ⟨t, rfl⟩
      exact ha
  | succ n ih =>
      rw [_root_.Path.concat_succ]
      apply imageNormal_trans f U V hinter hzeroV
      · exact ih (a ∘ Fin.castSucc) (fun i => p i.castSucc) ha
          (fun i => hp i.castSucc)
      · exact hp (Fin.last n)

private theorem imageNormal_end_left (f : C(X, Y)) (U V : Set X)
    (hinter : IsPathConnected (U ∩ V)) (hzeroV : LoopMapZero f V)
    {a b : X} (p : _root_.Path a b) (hp : ImageNormal f U V p) (hb : b ∈ U) :
    ∃ q : _root_.Path a b, range q ⊆ U ∧ imageClass f p = imageClass f q := by
  rcases hp with h | ⟨z, hz, q, r, hq, hr, hpqr⟩
  · exact h
  · have hb' : b ∈ U ∩ V := ⟨hb, hr r.target_mem_range⟩
    let k : _root_.Path z b := (hinter.joinedIn z hz b hb').somePath
    have hk : range k ⊆ U ∩ V := by
      rintro _ ⟨s, rfl⟩
      exact (hinter.joinedIn z hz b hb').somePath_mem s
    have hrk := imageClass_eq_of_loopMapZero f V hzeroV r k hr
      (fun _ h => (hk h).2)
    refine ⟨q.trans k, range_trans_subset q k hq (fun _ h => (hk h).1), ?_⟩
    rw [imageClass_trans, hpqr, hrk]

/-- Relative surjectivity onto left-path images. Only right-side loop images
are killed. Neither side needs to be path connected. -/
theorem exists_image_equivalent_path_in_left (f : C(X, Y)) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (hinter : IsPathConnected (U ∩ V)) (hzeroV : LoopMapZero f V)
    {x y : X} (p : _root_.Path x y) (hx : x ∈ U) (hy : y ∈ U) :
    ∃ q : _root_.Path x y, range q ⊆ U ∧ imageClass f p = imageClass f q := by
  obtain ⟨n, hn, hp⟩ :=
    DifferentialGeometry.Topology.VanKampen.Path.exists_isCovered p hU hV hcover
  let a : Fin (n + 1) → X := p ∘ standardTime n
  let segments : ∀ i : Fin n, _root_.Path (a i.castSucc) (a i.succ) :=
    standardSubpath p
  have ha : a 0 ∈ U := by simpa [a] using hx
  have hb : a (Fin.last n) ∈ U := by simpa [a, standardTime_last hn] using hy
  have hnormal := imageNormal_concat f U V hinter hzeroV a segments ha hp
  obtain ⟨q, hq, heq⟩ :=
    imageNormal_end_left f U V hinter hzeroV (_root_.Path.concat a segments) hnormal hb
  have hleft : x = a 0 := by simp [a]
  have hright : y = a (Fin.last n) := by simp [a, standardTime_last hn]
  refine ⟨q.cast hleft hright, ?_, ?_⟩
  · simpa only [_root_.Path.cast_coe] using hq
  · have hstd : imageClass f (standardConcat p hn) = imageClass f p :=
      congrArg (fun γ : _root_.Path.Homotopic.Quotient x y => γ.map f)
        (standardConcat_quotient_eq p hn)
    apply hstd.symm.trans
    change imageClass f ((_root_.Path.concat a segments).cast hleft hright) =
      imageClass f (q.cast hleft hright)
    rw [imageClass_cast, imageClass_cast, heq]

/-- Zero loop images glue over two open sets with path-connected overlap.
There is no connectedness hypothesis on either open set. -/
theorem loopMapZero_of_open_cover (f : C(X, Y)) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (hinter : IsPathConnected (U ∩ V))
    (hzeroU : LoopMapZero f U) (hzeroV : LoopMapZero f V) :
    LoopMapZero f univ := by
  intro x p _
  have hx : x ∈ U ∪ V := by rw [hcover]; trivial
  rcases hx with hxU | hxV
  · obtain ⟨q, hq, heq⟩ :=
      exists_image_equivalent_path_in_left f U V hU hV hcover hinter hzeroV p hxU hxU
    exact heq.trans (hzeroU x q hq)
  · have hcover' : V ∪ U = univ := by simpa only [union_comm] using hcover
    have hinter' : IsPathConnected (V ∩ U) := by simpa only [inter_comm] using hinter
    obtain ⟨q, hq, heq⟩ :=
      exists_image_equivalent_path_in_left f V U hV hU hcover' hinter' hzeroU p hxV hxV
    exact heq.trans (hzeroV x q hq)

theorem loopMapZero_of_fundamentalGroup_map_eq_one (f : C(X, Y)) (U : Set X)
    (hzero : ∀ (x : U) (g : FundamentalGroup U x),
      FundamentalGroup.map (f.comp (subsetInclusion U)) x g = 1) :
    LoopMapZero f U := by
  intro x p hp
  let xU : U := ⟨x, hp p.source_mem_range⟩
  let q : _root_.Path xU xU :=
    { toFun := fun t => ⟨p t, hp (mem_range_self t)⟩
      continuous_toFun := p.continuous.subtype_mk _
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  have h := hzero xU (_root_.Path.Homotopic.Quotient.mk q)
  change imageClass (f.comp (subsetInclusion U)) q =
    _root_.Path.Homotopic.Quotient.refl (f x) at h
  have heq : imageClass (f.comp (subsetInclusion U)) q = imageClass f p := by
    unfold imageClass
    congr 1
  exact heq.symm.trans h

/-- The desired all-basepoint relative van Kampen statement, in the same
`FundamentalGroup.map ... = 1` form used by the surface-compression kernel. -/
theorem fundamentalGroup_map_eq_one_of_open_cover (f : C(X, Y)) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (hinter : IsPathConnected (U ∩ V))
    (hzeroU : ∀ (x : U) (g : FundamentalGroup U x),
      FundamentalGroup.map (f.comp (subsetInclusion U)) x g = 1)
    (hzeroV : ∀ (x : V) (g : FundamentalGroup V x),
      FundamentalGroup.map (f.comp (subsetInclusion V)) x g = 1) :
    ∀ (x : X) (g : FundamentalGroup X x), FundamentalGroup.map f x g = 1 := by
  have hzero := loopMapZero_of_open_cover f U V hU hV hcover hinter
    (loopMapZero_of_fundamentalGroup_map_eq_one f U hzeroU)
    (loopMapZero_of_fundamentalGroup_map_eq_one f V hzeroV)
  intro x g
  induction g using _root_.Path.Homotopic.Quotient.ind with
  | mk p =>
      change imageClass f p = _root_.Path.Homotopic.Quotient.refl (f x)
      exact hzero x p (subset_univ _)

end RauzyN4.BingOpenCoverNullMap

end
end OriginBingOpenCoverNullMap

section OriginBingOriginalDeletedDiskKernel

noncomputable section

open Set Topology Metric
open DifferentialGeometry.Topology
open scoped ContinuousMap unitInterval

namespace RauzyN4.BingOriginalDeletedDiskKernel

open R148ActualEuclideanBoundarySphere
open BingCommonSideRetractionBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

abbrev SourceDisk := BingLocalDiskNeighborhoodKernel.SourceDisk

def incl {E : Type*} [TopologicalSpace E] {X Y : Set E} (h : X ⊆ Y) : C(X,Y) :=
  ⟨Set.inclusion h, continuous_inclusion h⟩

private theorem groups_of_circles {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (hn : ∀ c : C(loopCircle,X), (f.comp c).Nullhomotopic) :
    ∀ x : X, ∀ g : FundamentalGroup X x, FundamentalGroup.map f x g = 1 := by
  intro x g
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  apply Path.Homotopic.Quotient.eq.mpr
  apply (pathToCircle_nullhomotopic_iff (q.map f.continuous)).mp
  rw [pathToCircle_natural]
  exact hn (pathToCircle q)

/-- Actual closed-component retraction, written as a total function continuous
on its open domain for use with the common straight-track construction. -/
private theorem total_component_retraction {a : Space3} (ha : a ∈ (range boundaryEmbedding)ᶜ) :
    let U := connectedComponentIn (range boundaryEmbedding)ᶜ a
    ∃ (D : Set Space3) (r : Space3 → Space3), IsOpen D ∧ closure U ⊆ D ∧
      ContinuousOn r D ∧ MapsTo r D (closure U) ∧ EqOn r id (closure U) := by
  classical
  let U := connectedComponentIn (range boundaryEmbedding)ᶜ a
  obtain ⟨D, hCD, R, hD, hfix, _⟩ :=
    BingClosedSideNeighborhoodRetraction.exists_small_open_neighborhood_retraction
      boundaryEmbedding boundaryEmbedding_isClosedEmbedding.isEmbedding a ha zero_lt_one
  let r : Space3 → Space3 := fun x => if hx : x ∈ D then (R ⟨x,hx⟩ : Space3) else x
  have he (x : D) : r x = (R x : Space3) := by simp [r,x.property]
  refine ⟨D,r,hD,hCD,?_,?_,?_⟩
  · apply continuousOn_iff_continuous_restrict.mpr
    exact (continuous_subtype_val.comp R.continuous).congr fun x => (he x).symm
  · intro x hx
    rw [he ⟨x,hx⟩]
    exact (R ⟨x,hx⟩).property
  · intro x hx
    rw [he ⟨x,hCD hx⟩]
    exact congrArg Subtype.val (hfix ⟨x,hx⟩)

private theorem groups_on_union {X₁ X₂ T : Set Space3}
    (h₁ : IsOpen X₁) (h₂ : IsOpen X₂) (hI : IsPathConnected (X₁ ∩ X₂))
    (hi₁ : X₁ ⊆ T) (hi₂ : X₂ ⊆ T)
    (hn₁ : ∀ c : C(loopCircle, ↥X₁), ((incl hi₁).comp c).Nullhomotopic)
    (hn₂ : ∀ c : C(loopCircle, ↥X₂), ((incl hi₂).comp c).Nullhomotopic) :
    ∀ x : ↥(X₁ ∪ X₂), ∀ g : FundamentalGroup ↥(X₁ ∪ X₂) x,
      FundamentalGroup.map (incl (union_subset hi₁ hi₂)) x g = 1 := by
  let Y := X₁ ∪ X₂
  let U : Set Y := Subtype.val ⁻¹' X₁
  let V : Set Y := Subtype.val ⁻¹' X₂
  let f : C(↥Y, ↥T) := incl (union_subset hi₁ hi₂)
  have hu : IsOpen U := h₁.preimage continuous_subtype_val
  have hv : IsOpen V := h₂.preimage continuous_subtype_val
  have huv : U ∪ V = univ := by
    apply eq_univ_of_forall
    intro x
    exact x.property
  have hisub : X₁ ∩ X₂ ⊆ Y := fun _ hx => Or.inl hx.1
  have hi : IsPathConnected (U ∩ V) := hI.preimage_coe hisub
  apply BingOpenCoverNullMap.fundamentalGroup_map_eq_one_of_open_cover f U V hu hv huv hi
  · apply groups_of_circles
    intro c
    let l : C(↥U, ↥X₁) := ⟨fun x => ⟨x.val.val, x.property⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
    exact hn₁ (l.comp c)
  · apply groups_of_circles
    intro c
    let l : C(↥V, ↥X₂) := ⟨fun x => ⟨x.val.val, x.property⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
    exact hn₂ (l.comp c)

/-- The kernel for a disk core with a specified larger original parameter
disk. The three patch relations are two-dimensional. Both complementary-side
fillings, both ambient retractions, the common overlap, and van Kampen are
constructed here. -/
theorem original_deleted_kernel_of_parameter_rim
    (p : C(SourceDisk, StandardSphere)) (hp : IsEmbedding p)
    (A : Set Space3) (hAc : IsClosed A)
    (hAD : A ⊆ range (boundaryEmbedding.comp p))
    (hRim : IsPathConnected (range (boundaryEmbedding.comp p) \ A))
    (hAway : Disjoint A (closure (euclideanBoundary \ range (boundaryEmbedding.comp p))))
    {W : Set Space3} (hW : IsOpen W) (hDW : range (boundaryEmbedding.comp p) ⊆ W) :
    ∃ (V : Set Space3) (hVW : V ⊆ W), IsOpen V ∧ A ⊆ V ∧
      ∀ x : ↥(V \ A), ∀ g : FundamentalGroup ↥(V \ A) x,
        FundamentalGroup.map (incl (sdiff_subset_sdiff_left hVW)) x g = 1 := by
  classical
  let D := range (boundaryEmbedding.comp p)
  let S := D \ A
  have hDS : D ⊆ range boundaryEmbedding := by
    rintro x ⟨q,rfl⟩
    exact mem_range_self (p q)
  have hAS := hAD.trans hDS
  obtain ⟨a,ha⟩ := euclideanInside_isConnected.nonempty
  obtain ⟨b,hb⟩ := euclideanOutside_isConnected.nonempty
  have ha' : a ∈ (range boundaryEmbedding)ᶜ := by
    rw [boundaryEmbedding_range]
    exact actualComplementPair.left_subset_compl ha
  have hb' : b ∈ (range boundaryEmbedding)ᶜ := by
    rw [boundaryEmbedding_range]
    exact actualComplementPair.right_subset_compl hb
  have heqa : connectedComponentIn (range boundaryEmbedding)ᶜ a = euclideanInside := by
    rw [boundaryEmbedding_range, connectedComponentIn_eq_inside ha]
  have heqb : connectedComponentIn (range boundaryEmbedding)ᶜ b = euclideanOutside := by
    rw [boundaryEmbedding_range, connectedComponentIn_eq_outside hb]
  obtain ⟨N₁,hi₁,hN₁,hD₁,hn₁⟩ :=
    BingClosedSideLoopKernel.exists_neighborhood_all_deleted_closed_side_loops_nullhomotopic
      boundaryEmbedding boundaryEmbedding_isClosedEmbedding.isEmbedding a ha'
      OriginalComplementOneULCCertified.boundary_embedding_small_circle_filling p hp A hAc hAS hW hDW
  obtain ⟨N₂,hi₂,hN₂,hD₂,hn₂⟩ :=
    BingClosedSideLoopKernel.exists_neighborhood_all_deleted_closed_side_loops_nullhomotopic
      boundaryEmbedding boundaryEmbedding_isClosedEmbedding.isEmbedding b hb'
      OriginalComplementOneULCCertified.boundary_embedding_small_circle_filling p hp A hAc hAS hW hDW
  rw [heqa] at hn₁
  rw [heqb] at hn₂
  obtain ⟨O₁,r₁,hO₁,hcO₁,hr₁,hm₁,hf₁⟩ := total_component_retraction ha'
  obtain ⟨O₂,r₂,hO₂,hcO₂,hr₂,hm₂,hf₂⟩ := total_component_retraction hb'
  rw [heqa] at hcO₁ hm₁ hf₁
  rw [heqb] at hcO₂ hm₂ hf₂
  have hSB : S ⊆ euclideanBoundary := fun _ hx => boundaryEmbedding_range.subset (hDS hx.1)
  have hs₁ := hSB.trans boundary_subset_closureInside
  have hs₂ := hSB.trans boundary_subset_closureOutside
  let N := N₁ ∩ N₂
  have hN : IsOpen N := hN₁.inter hN₂
  have hDN : D ⊆ N := fun _ hx => ⟨hD₁ hx,hD₂ hx⟩
  have hNT : N \ A ⊆ W \ A := fun _ hx => ⟨hi₁ hx.1.1,hx.2⟩
  have hsN : S ⊆ N \ A := fun _ hx => ⟨hDN hx.1,hx.2⟩
  obtain ⟨B,hBo,hBp,hSB',hBT,htr₁,htr₂⟩ := exists_common_track_neighborhood
    hRim (hN.sdiff hAc) hsN hO₁ hO₂ (hs₁.trans hcO₁) (hs₂.trans hcO₂)
    r₁ r₂ hr₁ hr₂ (hf₁.mono hs₁) (hf₂.mono hs₂)
  let V := N \ closure (euclideanBoundary \ D)
  have hV : IsOpen V := hN.sdiff isClosed_closure
  have hVN : V ⊆ N := sdiff_subset
  have hVW : V ⊆ W := fun _ hx => hi₁ (hVN hx).1
  have hAV : A ⊆ V := fun _ hx => ⟨hDN (hAD hx), disjoint_left.mp hAway hx⟩
  have hVB : (V \ A) ∩ euclideanBoundary ⊆ B := by
    intro x hx
    apply hSB'
    refine ⟨?_,hx.1.2⟩
    by_contra hxd
    exact hx.1.1.2 (subset_closure ⟨hx.2,hxd⟩)
  let X₁ := (V ∩ euclideanInside) ∪ B
  let X₂ := (V ∩ euclideanOutside) ∪ B
  obtain ⟨hX₁,hX₂,hcover,hEq⟩ := cover_by_sides_and_patch hV
    euclideanInside_isOpen euclideanOutside_isOpen hBo euclideanInside_disjoint_outside
    euclideanInside_union_outside.symm.subset hVB
  have haN : V ∩ euclideanInside ⊆ N \ A := fun _ hx =>
    ⟨hVN hx.1,fun hxa => actualComplementPair.left_subset_compl hx.2
      (boundaryEmbedding_range.subset (hAS hxa))⟩
  have hbN : V ∩ euclideanOutside ⊆ N \ A := fun _ hx =>
    ⟨hVN hx.1,fun hxa => actualComplementPair.right_subset_compl hx.2
      (boundaryEmbedding_range.subset (hAS hxa))⟩
  have ht₁ := tracks_on_enlarged_side r₁ haN (hf₁.mono subset_closure) htr₁
  have ht₂ := tracks_on_enlarged_side r₂ hbN (hf₂.mono subset_closure) htr₂
  have hXT₁ : X₁ ⊆ W \ A := (union_subset haN (fun _ hx => (hBT hx).2)).trans hNT
  have hXT₂ : X₂ ⊆ W \ A := (union_subset hbN (fun _ hx => (hBT hx).2)).trans hNT
  have hXO₁ : X₁ ⊆ O₁ := union_subset (fun _ hx => hcO₁ (subset_closure hx.2))
    (fun _ hx => (hBT hx).1.1)
  have hXO₂ : X₂ ⊆ O₂ := union_subset (fun _ hx => hcO₂ (subset_closure hx.2))
    (fun _ hx => (hBT hx).1.2)
  have hmt₁ : MapsTo r₁ X₁ ((closure euclideanInside ∩ N₁) \ A) := by
    intro x hx
    have hz := ht₁ x hx (right_mem_segment ℝ x (r₁ x))
    exact ⟨⟨hm₁ (hXO₁ hx),hz.1.1⟩,hz.2⟩
  have hmt₂ : MapsTo r₂ X₂ ((closure euclideanOutside ∩ N₂) \ A) := by
    intro x hx
    have hz := ht₂ x hx (right_mem_segment ℝ x (r₂ x))
    exact ⟨⟨hm₂ (hXO₂ hx),hz.1.2⟩,hz.2⟩
  have hCT₁ : (closure euclideanInside ∩ N₁) \ A ⊆ W \ A :=
    fun _ hx => ⟨hi₁ hx.1.2,hx.2⟩
  have hCT₂ : (closure euclideanOutside ∩ N₂) \ A ⊆ W \ A :=
    fun _ hx => ⟨hi₂ hx.1.2,hx.2⟩
  have hnull₁ := nullhomotopic_on_retracted_enlargement hXT₁ hCT₁ hXO₁ r₁ hr₁ hmt₁
    (fun x hx => (ht₁ x hx).trans hNT) hn₁
  have hnull₂ := nullhomotopic_on_retracted_enlargement hXT₂ hCT₂ hXO₂ r₂ hr₂ hmt₂
    (fun x hx => (ht₂ x hx).trans hNT) hn₂
  have hI : IsPathConnected (X₁ ∩ X₂) := hEq.symm ▸ hBp
  have hzero := groups_on_union hX₁ hX₂ hI hXT₁ hXT₂ hnull₁ hnull₂
  refine ⟨V,hVW,hV,hAV,?_⟩
  intro x g
  let j : C(↥(V \ A), ↥(X₁ ∪ X₂)) := incl hcover
  let k : C(↥(X₁ ∪ X₂), ↥(W \ A)) := incl (union_subset hXT₁ hXT₂)
  have hz := hzero (j x) (FundamentalGroup.map j x g)
  change Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.map g j) k =
    Path.Homotopic.Quotient.refl (k (j x)) at hz
  rw [← Path.Homotopic.Quotient.map_comp] at hz
  exact hz

end RauzyN4.BingOriginalDeletedDiskKernel

end
end OriginBingOriginalDeletedDiskKernel

section OriginBingOriginalDiskExteriorObstacle

/-!
An actual closed connected unbounded obstacle outside an original disk
core.  The obstacle contains the complement of a prescribed neighborhood,
so a bounded ball avoiding it is contained in that entire neighborhood.

The proof of connectedness of the original core complement uses the two
actual connected complementary sides and one undeleted boundary point.
No endpoint-access path, ambient collar, or tame disk is required.

Prepared for independent compilation.
-/

noncomputable section
open Set Topology Metric
open DifferentialGeometry.Topology
open scoped ContinuousMap

namespace RauzyN4.BingOriginalDiskExteriorObstacle

open R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

abbrev Space3 := EuclideanSpace ℝ (Fin 3)
abbrev Space2 := EuclideanSpace ℝ (Fin 2)
abbrev SourceDisk := BingLocalDiskNeighborhoodKernel.SourceDisk

/-- Deleting any proper subset of the actual boundary leaves the ambient
space connected.  The subset need not itself be locally flat or cellular. -/
theorem original_boundary_subset_complement_connected
    (A : Set Space3) (hAS : A ⊆ euclideanBoundary)
    (hproper : (euclideanBoundary \ A).Nonempty) : IsConnected Aᶜ := by
  obtain ⟨q, hqS, hqA⟩ := hproper
  have hI : IsConnected (insert q euclideanInside) :=
    euclideanInside_isConnected.subset_closure (subset_insert q _) (by
      rintro x (rfl | hx)
      · exact boundary_subset_closureInside hqS
      · exact subset_closure hx)
  have hO : IsConnected (insert q euclideanOutside) :=
    euclideanOutside_isConnected.subset_closure (subset_insert q _) (by
      rintro x (rfl | hx)
      · exact boundary_subset_closureOutside hqS
      · exact subset_closure hx)
  let S := insert q euclideanInside ∪ insert q euclideanOutside
  have hS : IsConnected S :=
    IsConnected.union ⟨q, mem_insert q _, mem_insert q _⟩ hI hO
  have hSA : S ⊆ Aᶜ := by
    rintro x ((rfl | hx) | (rfl | hx))
    · exact hqA
    · exact fun hA => actualComplementPair.left_subset_compl hx (hAS hA)
    · exact hqA
    · exact fun hA => actualComplementPair.right_subset_compl hx (hAS hA)
  have hAcl : Aᶜ ⊆ closure S := by
    intro x _
    rcases closures_union_eq_univ.symm.subset (mem_univ x) with hx | hx
    · exact closure_mono (fun y hy => Or.inl (Or.inr hy)) hx
    · exact closure_mono (fun y hy => Or.inr (Or.inr hy)) hx
  exact hS.subset_closure hSA hAcl

/-- A compact set with connected complement admits a closed connected
unbounded obstacle containing the complement of any prescribed neighborhood. -/
theorem exists_connected_unbounded_exterior_obstacle
    (A : Set Space3) (hA : IsCompact A) (hAc : IsConnected Aᶜ)
    {W : Set Space3} (hWo : IsOpen W) (hAW : A ⊆ W) :
    ∃ C : Set Space3, IsClosed C ∧ IsConnected C ∧ ¬ Bornology.IsBounded C ∧
      Disjoint A C ∧ Wᶜ ⊆ C := by
  obtain ⟨R₀, hAR₀⟩ := hA.isBounded.subset_ball (0 : Space3)
  let R := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hAR : A ⊆ ball (0 : Space3) R :=
    hAR₀.trans (ball_subset_ball (le_max_left _ _))
  let E : Set Space3 := (ball (0 : Space3) R)ᶜ
  have hEc : IsConnected E := by
    have hdim : 1 < Module.rank ℝ Space3 := by
      rw [← Module.finrank_eq_rank]
      norm_num [Space3]
    have h := (isPathConnected_compl_closedBall hdim (0 : Space3) R).isConnected.closure
    rw [closure_compl, interior_closedBall (0 : Space3) (ne_of_gt hR)] at h
    exact h
  have hEA : E ⊆ Aᶜ := fun x hx hxA => hx (hAR hxA)
  obtain ⟨a, ha⟩ := hEc.nonempty
  let K : Set Space3 := closedBall (0 : Space3) R ∩ Wᶜ
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right hWo.isClosed_compl
  have hKA : K ⊆ Aᶜ := fun x hx hxA => hx.2 (hAW hxA)
  letI : LocallyCompactSpace ↥(Aᶜ) := hA.isClosed.isOpen_compl.locallyCompactSpace
  letI : LocallyPathConnectedSpace ↥(Aᶜ) := hA.isClosed.isOpen_compl.locallyPathConnectedSpace
  letI : ConnectedSpace ↥(Aᶜ) := isConnected_iff_connectedSpace.mp hAc
  let K' : Set ↥(Aᶜ) := (Subtype.val : ↥(Aᶜ) → Space3) ⁻¹' K
  have hK' : IsCompact K' := Topology.IsInducing.subtypeVal.isCompact_preimage'
    hK (by rw [Subtype.range_val]; exact hKA)
  obtain ⟨V, _hVo, hVc, haV, hKV, hVcompact⟩ :=
    DifferentialGeometry.exists_isOpen_isConnected_isCompact_closure_superset
      (⟨a, hEA ha⟩ : ↥(Aᶜ)) hK'
  let L : Set Space3 := Subtype.val '' closure V
  have hL : IsCompact L := hVcompact.image continuous_subtype_val
  have hLc : IsConnected L := hVc.closure.image _ continuous_subtype_val.continuousOn
  have hLA : L ⊆ Aᶜ := by
    rintro x ⟨y, _, rfl⟩
    exact y.property
  have haL : a ∈ L := ⟨⟨a, hEA ha⟩, subset_closure haV, rfl⟩
  have hKL : K ⊆ L := by
    intro x hx
    exact ⟨⟨x, hKA hx⟩, subset_closure (hKV hx), rfl⟩
  let C := E ∪ L
  have hCA : C ⊆ Aᶜ := union_subset hEA hLA
  refine ⟨C, isOpen_ball.isClosed_compl.union hL.isClosed,
    IsConnected.union ⟨a, ha, haL⟩ hEc hLc, ?_, ?_, ?_⟩
  · intro hbounded
    have hcover : (univ : Set Space3) ⊆ closedBall (0 : Space3) R ∪ C := by
      intro x _
      by_cases hx : x ∈ ball (0 : Space3) R
      · exact Or.inl (ball_subset_closedBall hx)
      · exact Or.inr (Or.inl hx)
    exact NormedSpace.unbounded_univ ℝ Space3
      (((isCompact_closedBall (0 : Space3) R).isBounded.union hbounded).subset hcover)
  · exact disjoint_left.mpr (fun x hxA hxC => hCA hxC hxA)
  · intro x hx
    by_cases hxR : x ∈ closedBall (0 : Space3) R
    · exact Or.inr (hKL ⟨hxR, hx⟩)
    · exact Or.inl (fun hb => hxR (ball_subset_closedBall hb))

/-- No complement-connectivity certificate is required for an actual
proper compact subset of the original boundary. -/
theorem original_boundary_subset_exterior_obstacle
    (A : Set Space3) (hA : IsCompact A) (hAS : A ⊆ euclideanBoundary)
    (hproper : (euclideanBoundary \ A).Nonempty)
    {W : Set Space3} (hWo : IsOpen W) (hAW : A ⊆ W) :
    ∃ C : Set Space3, IsClosed C ∧ IsConnected C ∧ ¬ Bornology.IsBounded C ∧
      Disjoint A C ∧ Wᶜ ⊆ C :=
  exists_connected_unbounded_exterior_obstacle A hA
    (original_boundary_subset_complement_connected A hAS hproper) hWo hAW

/-- An explicit radius-r core in an actual embedded parameter disk. -/
def originalDiskCore (p : C(SourceDisk, StandardSphere)) (r : ℝ) : Set Space3 :=
  (boundaryEmbedding.comp p) '' {x : SourceDisk | ‖(x : Space2)‖ ≤ r}

theorem originalDiskCore_isCompact (p : C(SourceDisk, StandardSphere)) (r : ℝ) :
    IsCompact (originalDiskCore p r) := by
  have hc : IsClosed {x : SourceDisk | ‖(x : Space2)‖ ≤ r} :=
    isClosed_le continuous_subtype_val.norm continuous_const
  exact hc.isCompact.image (boundaryEmbedding.continuous.comp p.continuous)

theorem originalDiskCore_subset_boundary (p : C(SourceDisk, StandardSphere)) (r : ℝ) :
    originalDiskCore p r ⊆ euclideanBoundary := by
  rintro x ⟨y, _, rfl⟩
  exact boundaryEmbedding_range.subset (mem_range_self (p y))

theorem originalDiskCore_isProper (p : C(SourceDisk, StandardSphere)) (hp : IsEmbedding p)
    {r : ℝ} (hr : r < 1) : (euclideanBoundary \ originalDiskCore p r).Nonempty := by
  obtain ⟨v, hv⟩ := exists_norm_eq Space2 (show (0 : ℝ) ≤ 1 by norm_num)
  let q : SourceDisk := ⟨v, by
    simpa only [mem_closedBall, dist_zero_right, hv] using (le_rfl : (1 : ℝ) ≤ 1)⟩
  refine ⟨boundaryEmbedding (p q), boundaryEmbedding_range.subset (mem_range_self (p q)), ?_⟩
  rintro ⟨x, hx, hxe⟩
  have hxq : x = q := hp.injective (boundaryEmbedding_isClosedEmbedding.injective hxe)
  have hle : (1 : ℝ) ≤ r := by
    rw [hxq] at hx
    change ‖v‖ ≤ r at hx
    simpa only [hv] using hx
  exact (not_le_of_gt hr) hle

/-- Actual original-disk specialization: the only geometric parameter
input is the original disk embedding; the connected unbounded obstacle
and all of its placement properties are outputs. -/
theorem original_disk_core_exterior_obstacle
    (p : C(SourceDisk, StandardSphere)) (hp : IsEmbedding p)
    {r : ℝ} (hr : r < 1)
    {W : Set Space3} (hWo : IsOpen W) (hAW : originalDiskCore p r ⊆ W) :
    ∃ C : Set Space3, IsClosed C ∧ IsConnected C ∧ ¬ Bornology.IsBounded C ∧
      Disjoint (originalDiskCore p r) C ∧ Wᶜ ⊆ C :=
  original_boundary_subset_exterior_obstacle (originalDiskCore p r)
    (originalDiskCore_isCompact p r) (originalDiskCore_subset_boundary p r)
    (originalDiskCore_isProper p hp hr) hWo hAW

end RauzyN4.BingOriginalDiskExteriorObstacle

end
end OriginBingOriginalDiskExteriorObstacle

section OriginBingPatchBallCompression

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap unitInterval
namespace RauzyN4.BingPatchBallCompression
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Last geometric step of the patch proof. The local fundamental-group
    calculation and the connected exterior obstacle are explicit inputs here;
    Sections 1–3 of the accompanying paper give their constructions. -/
theorem plBall_of_punctured_kernel
    {K T V : Set E} (hK : IsCompact K) (hcK : IsConnected K)
    (hT : IsClosed T) (hcT : IsConnected T) (huT : ¬ Bornology.IsBounded T)
    (hd : Disjoint K T) (hV : IsOpen V) (hKV : K ⊆ V) (hVT : V ⊆ Tᶜ)
    (kernel : ∀ y : ↥(V \ K), ∀ g : FundamentalGroup ↥(V \ K) y,
      FundamentalGroup.map
        (⟨Set.inclusion (sdiff_subset_sdiff_left hVT), continuous_inclusion _⟩ :
          C(↥(V \ K), ↥(Tᶜ \ K))) y g = 1) :
    ∃ B : Set E, IsPLBall 3 B ∧ K ⊆ interior B ∧ B ⊆ Tᶜ := by
  classical
  have hdim : Module.finrank ℝ E = 3 := by simp [E]
  obtain ⟨L, hLf, hL, hLc, _, _, hLV, hSep⟩ :=
    exists_connected_separating_surface hdim hK hcK hT hcT hd hV hKV
  letI := hLf.to_subtype
  let U := Tᶜ \ K
  have hU : IsOpen U := hT.isOpen_compl.sdiff hK.isClosed
  have hLU' : L.space ⊆ V \ K := fun x hx =>
    ⟨hLV hx, fun hk => hSep.left_subset_compl hk hx⟩
  have hVU : V \ K ⊆ U := fun x hx => ⟨hVT hx.1, hx.2⟩
  have hLU := hLU'.trans hVU
  let j : C(L.space, ↥(V \ K)) := ⟨Set.inclusion hLU', continuous_inclusion _⟩
  let i : C(↥(V \ K), U) := ⟨Set.inclusion hVU, continuous_inclusion _⟩
  have hz (x : L.space) (g : FundamentalGroup L.space x) :
      FundamentalGroup.map
        (⟨Set.inclusion hLU, continuous_inclusion _⟩ : C(L.space, U)) x g = 1 :=
    BingDiskAttachmentKernel.fundamentalGroup_map_eq_one_of_subset j i kernel x g
  obtain ⟨P, hPf, _, _, _, _, _, ps, pSphere⟩ :=
    BingSurfaceCompressionKernel.exists_separating_PL_sphere_of_zero_inclusion
      hdim hU hcK.isPreconnected hcT.isPreconnected
      (show K ⊆ Uᶜ from fun _ hk hu => hu.2 hk)
      (show T ⊆ Uᶜ from fun _ ht hu => hu.1 ht)
      L hLf hL hLc hLU hSep hz
  letI := hPf.to_subtype
  obtain ⟨B, hB, hfr, hb, hsplit, hdisj, _, hExt, _⟩ :=
    pSphere.exists_isPLBall_complement_components
  have hop : IsOpen Bᶜ := hB.isPolyhedron.isClosed.isOpen_compl
  have hTsplit : T ⊆ interior B ∪ Bᶜ := hsplit ▸ ps.right_subset_compl
  have hTOut : T ⊆ Bᶜ := by
    rcases hcT.isPreconnected.subset_or_subset isOpen_interior hop hdisj hTsplit with h | h
    · exact (huT (hb.subset (h.trans interior_subset))).elim
    · exact h
  refine ⟨B, hB, ?_, fun _ hx ht => hTOut ht hx⟩
  intro x hx
  rcases (show x ∈ interior B ∪ Bᶜ from hsplit ▸ ps.left_subset_compl hx) with hin | hout
  · exact hin
  · obtain ⟨y, hy⟩ := hcT.nonempty
    have hPB : P.space ⊆ B := hfr ▸ hB.isPolyhedron.isClosed.frontier_subset
    have hsame : Bᶜ ⊆ connectedComponentIn P.spaceᶜ x :=
      hExt.isPreconnected.subset_connectedComponentIn hout (compl_subset_compl.mpr hPB)
    exact (ps.not_mem_connectedComponentIn hx hy (hsame (hTOut hy))).elim

end RauzyN4.BingPatchBallCompression

end
end OriginBingPatchBallCompression

section OriginBingOriginalChartDiskKernel

noncomputable section

open Set Topology Metric
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingOriginalChartDiskKernel

open R148ActualEuclideanBoundarySphere
open BingOriginalDeletedDiskKernel (incl)

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

abbrev Space2 := EuclideanSpace ℝ (Fin 2)
abbrev SourceDisk := BingLocalDiskNeighborhoodKernel.SourceDisk

/-- A compact disk on the original sphere, defined in an actual plane chart. -/
def chartDisk (φ : Space2 → StandardSphere) (r : ℝ) : Set Space3 :=
  (fun x => boundaryEmbedding (φ x)) '' closedBall (0 : Space2) r

theorem planar_rim_path_connected {r b : ℝ} (hr : 0 < r) (hrb : r < b) :
    IsPathConnected (closedBall (0 : Space2) b \ closedBall 0 r) := by
  let f : ℝ × Space2 → Space2 := fun z => z.1 • z.2
  have hf : Continuous f := continuous_fst.smul continuous_snd
  have hI : IsPathConnected (Ioc r b) :=
    (show Convex ℝ (Ioc r b) from convex_Ioc r b).isPathConnected ⟨b,hrb,le_rfl⟩
  have hrank : Module.rank ℝ Space2 = 2 :=
    (Module.rank_eq_ofNat_iff_finrank_eq_ofNat 2).mpr (by simp [Space2])
  have hS : IsPathConnected (sphere (0 : Space2) 1) :=
    isPathConnected_sphere (by rw [hrank]; exact Cardinal.one_lt_two) 0 (by norm_num)
  have hset : f '' ((Ioc r b) ×ˢ sphere (0 : Space2) 1) =
      closedBall (0 : Space2) b \ closedBall 0 r := by
    ext x
    constructor
    · rintro ⟨⟨t,u⟩,⟨ht,hu⟩,rfl⟩
      have hu' : ‖u‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hu
      change t • u ∈ closedBall (0 : Space2) b \ closedBall 0 r
      simpa only [mem_sdiff,mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_pos (hr.trans ht.1),hu',mul_one,not_le] using And.intro ht.2 ht.1
    · intro hx
      have hx' : ‖x‖ ≤ b ∧ r < ‖x‖ := by
        simpa only [mem_sdiff,mem_closedBall,dist_zero_right,not_le] using hx
      have hxp : 0 < ‖x‖ := hr.trans hx'.2
      refine ⟨(‖x‖,‖x‖⁻¹ • x),⟨⟨hx'.2,hx'.1⟩,?_⟩,?_⟩
      · simp [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hxp),hxp.ne']
      · change ‖x‖ • (‖x‖⁻¹ • x) = x
        simp [smul_smul,hxp.ne']
  rw [← hset]
  exact (hI.prod hS).image hf

theorem exists_larger_source_disk {r : ℝ} (hr : 0 < r)
    {Q : Set Space2} (hQ : IsOpen Q) (hcQ : closedBall (0 : Space2) r ⊆ Q) :
    ∃ b : ℝ, r < b ∧ closedBall (0 : Space2) b ⊆ Q := by
  obtain ⟨η,hη,hbuffer⟩ := (isCompact_closedBall (0 : Space2) r).exists_thickening_subset_open hQ hcQ
  rw [thickening_closedBall hη hr.le] at hbuffer
  exact ⟨r + η / 2, by linarith, (closedBall_subset_ball (by linarith)).trans hbuffer⟩

/-- The unit-disk parametrization of the radius-b part of a plane chart. -/
def chartParameter (φ : Space2 → StandardSphere) (hφ : IsOpenEmbedding φ) (b : ℝ) :
    C(SourceDisk, StandardSphere) :=
  ⟨fun x => φ (b • (x : Space2)), by
    have hc : Continuous (fun x : SourceDisk => b • (x : Space2)) :=
      by fun_prop
    exact hφ.continuous.comp hc⟩

private theorem chartParameter_embedding {φ : Space2 → StandardSphere}
    (hφ : IsOpenEmbedding φ) {b : ℝ} (hb : 0 < b) :
    IsEmbedding (chartParameter φ hφ b) := by
  suffices hi : Function.Injective (chartParameter φ hφ b) by
    exact ((chartParameter φ hφ b).continuous.isClosedEmbedding hi).isEmbedding
  intro x y he
  have hxy : b • (x : Space2) = b • (y : Space2) := hφ.injective he
  apply Subtype.ext
  simpa [smul_smul,hb.ne'] using congrArg (fun z : Space2 => b⁻¹ • z) hxy

private theorem chartParameter_range {φ : Space2 → StandardSphere}
    (hφ : IsOpenEmbedding φ) {b : ℝ} (hb : 0 < b) :
    range (boundaryEmbedding.comp (chartParameter φ hφ b)) = chartDisk φ b := by
  ext z
  constructor
  · rintro ⟨u,rfl⟩
    refine ⟨b • (u : Space2),?_,rfl⟩
    have hu : ‖(u : Space2)‖ ≤ 1 := by
      simpa only [mem_closedBall,dist_zero_right] using u.property
    simpa only [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hb,
      mul_one] using mul_le_mul_of_nonneg_left hu hb.le
  · rintro ⟨x,hx,rfl⟩
    have hx' : ‖x‖ ≤ b := by simpa only [mem_closedBall,dist_zero_right] using hx
    let u := b⁻¹ • x
    have hu : u ∈ closedBall (0 : Space2) 1 := by
      simpa [u,mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hb),abs_of_pos hb,hb.ne'] using
        mul_le_mul_of_nonneg_left hx' (inv_pos.mpr hb).le
    refine ⟨⟨u,hu⟩,?_⟩
    change boundaryEmbedding (φ (b • (b⁻¹ • x))) = _
    simp [smul_smul,hb.ne']

private theorem image_sdiff_of_injective {X Y : Type*} {f : X → Y}
    (hf : Function.Injective f) (P Q : Set X) : f '' (P \ Q) = (f '' P) \ (f '' Q) := by
  ext y
  constructor
  · rintro ⟨x,⟨hx,hq⟩,rfl⟩
    refine ⟨⟨x,hx,rfl⟩,?_⟩
    rintro ⟨z,hz,he⟩
    exact hq ((hf he) ▸ hz)
  · rintro ⟨⟨x,hx,rfl⟩,hn⟩
    exact ⟨x,⟨hx,fun hq => hn ⟨x,hq,rfl⟩⟩,rfl⟩

/-- The two-sided deleted neighborhood kernel for a specified original disk.
The outer disk, its annular rim, the complement clearance, and the neighborhood
are all produced from the supplied open set. -/
theorem chart_disk_deleted_kernel (φ : Space2 → StandardSphere) (hφ : IsOpenEmbedding φ)
    {r : ℝ} (hr : 0 < r) {W : Set Space3} (hW : IsOpen W) (hAW : chartDisk φ r ⊆ W) :
    ∃ (V : Set Space3) (hVW : V ⊆ W), IsOpen V ∧ chartDisk φ r ⊆ V ∧
      ∀ x : ↥(V \ chartDisk φ r), ∀ g : FundamentalGroup ↥(V \ chartDisk φ r) x,
        FundamentalGroup.map (incl (sdiff_subset_sdiff_left hVW)) x g = 1 := by
  let f : Space2 → Space3 := fun x => boundaryEmbedding (φ x)
  have hf : Continuous f := boundaryEmbedding.continuous.comp hφ.continuous
  have hfi : Function.Injective f := boundaryEmbedding_injective.comp hφ.injective
  obtain ⟨b,hrb,hbW⟩ := exists_larger_source_disk hr (hW.preimage hf)
    (fun x hx => hAW ⟨x,hx,rfl⟩)
  have hb := hr.trans hrb
  let p := chartParameter φ hφ b
  have heq : range (boundaryEmbedding.comp p) = chartDisk φ b := chartParameter_range hφ hb
  have hAc : IsClosed (chartDisk φ r) := ((isCompact_closedBall (0 : Space2) r).image hf).isClosed
  have hAD : chartDisk φ r ⊆ chartDisk φ b := image_mono (closedBall_subset_closedBall hrb.le)
  have hRim : IsPathConnected (chartDisk φ b \ chartDisk φ r) := by
    change IsPathConnected ((f '' closedBall 0 b) \ (f '' closedBall 0 r))
    rw [← image_sdiff_of_injective hfi]
    exact (planar_rim_path_connected hr hrb).image hf
  let K : Set StandardSphere := (φ '' ball (0 : Space2) b)ᶜ
  have hK : IsClosed K := (hφ.isOpenMap _ isOpen_ball).isClosed_compl
  have hC : IsClosed (boundaryEmbedding '' K) := (hK.isCompact.image boundaryEmbedding.continuous).isClosed
  have hS : euclideanBoundary \ chartDisk φ b ⊆ boundaryEmbedding '' K := by
    rintro z ⟨hz,hn⟩
    obtain ⟨s,rfl⟩ := boundaryEmbedding_range.symm.subset hz
    refine ⟨s,?_,rfl⟩
    rintro ⟨x,hx,rfl⟩
    exact hn ⟨x,ball_subset_closedBall hx,rfl⟩
  have hsep : Disjoint (chartDisk φ r) (closure (euclideanBoundary \ chartDisk φ b)) := by
    apply disjoint_left.mpr
    rintro z ⟨x,hx,rfl⟩ hz
    obtain ⟨s,hs,he⟩ := closure_minimal hS hC hz
    exact hs ((boundaryEmbedding_injective he).symm ▸
      (show φ x ∈ φ '' ball (0 : Space2) b from ⟨x,closedBall_subset_ball hrb hx,rfl⟩))
  have hDW : chartDisk φ b ⊆ W := by
    rintro z ⟨x,hx,rfl⟩
    exact hbW hx
  apply BingOriginalDeletedDiskKernel.original_deleted_kernel_of_parameter_rim p
    (chartParameter_embedding hφ hb) (chartDisk φ r) hAc
  · rwa [heq]
  · rwa [heq]
  · rwa [heq]
  · exact hW
  · rwa [heq]

/-- Every chart disk on the original boundary has a PL 3-ball neighborhood in
any prescribed ambient open neighborhood. -/
theorem chart_disk_pl_ball (φ : Space2 → StandardSphere) (hφ : IsOpenEmbedding φ)
    {r : ℝ} (hr : 0 < r) {W : Set Space3} (hW : IsOpen W) (hAW : chartDisk φ r ⊆ W) :
    ∃ B : Set Space3, IsPLBall 3 B ∧ chartDisk φ r ⊆ interior B ∧ B ⊆ W := by
  let f : Space2 → Space3 := fun x => boundaryEmbedding (φ x)
  have hf : Continuous f := boundaryEmbedding.continuous.comp hφ.continuous
  have hfi : Function.Injective f := boundaryEmbedding_injective.comp hφ.injective
  have hA : IsCompact (chartDisk φ r) := (isCompact_closedBall (0 : Space2) r).image hf
  have hconn : IsConnected (chartDisk φ r) :=
    ((convex_closedBall (0 : Space2) r).isConnected ⟨0,mem_closedBall_self hr.le⟩).image f hf.continuousOn
  have hAS : chartDisk φ r ⊆ euclideanBoundary := by
    rintro z ⟨x,hx,rfl⟩
    exact boundaryEmbedding_range.subset (mem_range_self (φ x))
  have hprop : (euclideanBoundary \ chartDisk φ r).Nonempty := by
    obtain ⟨x,_,hxr⟩ := (planar_rim_path_connected hr (lt_add_one r)).nonempty
    refine ⟨f x,boundaryEmbedding_range.subset (mem_range_self (φ x)),?_⟩
    rintro ⟨y,hy,he⟩
    exact hxr ((hfi he) ▸ hy)
  obtain ⟨T,hT,hcT,huT,hd,hout⟩ :=
    BingOriginalDiskExteriorObstacle.original_boundary_subset_exterior_obstacle
      (chartDisk φ r) hA hAS hprop hW hAW
  have hAT : chartDisk φ r ⊆ Tᶜ := fun _ hx => disjoint_left.mp hd hx
  obtain ⟨V,hVT,hV,hAV,k⟩ := chart_disk_deleted_kernel φ hφ hr hT.isOpen_compl hAT
  obtain ⟨B,hB,hAB,hBT⟩ := BingPatchBallCompression.plBall_of_punctured_kernel
    hA hconn hT hcT huT hd hV hAV hVT k
  refine ⟨B,hB,hAB,?_⟩
  intro x hx
  by_contra hn
  exact hBT hx (hout hn)

local instance : Fact (Module.finrank ℝ Space3 = 2 + 1) := ⟨by simp [Space3]⟩

/-- An explicit global plane chart on the actual parameter sphere. -/
def stereoParameter (pole : StandardSphere) : Space2 → StandardSphere :=
  (stereographic' 2 pole).symm

theorem stereoParameter_open (pole : StandardSphere) : IsOpenEmbedding (stereoParameter pole) :=
  (stereographic' 2 pole).symm.isOpenEmbedding (by simp)

theorem original_stereographic_disk_pl_ball (pole : StandardSphere)
    {r : ℝ} (hr : 0 < r) {W : Set Space3} (hW : IsOpen W)
    (hAW : chartDisk (stereoParameter pole) r ⊆ W) :
    ∃ B : Set Space3, IsPLBall 3 B ∧ chartDisk (stereoParameter pole) r ⊆ interior B ∧ B ⊆ W :=
  chart_disk_pl_ball (stereoParameter pole) (stereoParameter_open pole) hr hW hAW

/-- On the unit parameter disk this is exactly the obstacle module's inner-core set. -/
theorem chartDisk_eq_originalDiskCore {φ : Space2 → StandardSphere} (hφ : IsOpenEmbedding φ)
    {r : ℝ} (hr : r ≤ 1) : chartDisk φ r =
      BingOriginalDiskExteriorObstacle.originalDiskCore (chartParameter φ hφ 1) r := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hx' : ‖x‖ ≤ r := by simpa only [mem_closedBall,dist_zero_right] using hx
    refine ⟨⟨x,closedBall_subset_closedBall hr hx⟩,hx',?_⟩
    change boundaryEmbedding (φ ((1 : ℝ) • x)) = _
    rw [one_smul]
  · rintro ⟨x,hx,rfl⟩
    refine ⟨(x : Space2),?_,?_⟩
    · simpa only [Set.mem_setOf_eq,mem_closedBall,dist_zero_right] using hx
    · change _ = boundaryEmbedding (φ ((1 : ℝ) • (x : Space2)))
      rw [one_smul]

end RauzyN4.BingOriginalChartDiskKernel

end
end OriginBingOriginalChartDiskKernel

section OriginBingOriginalInnerDiskBall

/-!
The local PL-ball producer for an arbitrary embedded original parameter
disk, after an arbitrary strict radial trimming of its source.

Two-dimensional invariance of domain is applied only in the PARAMETER
sphere.  It supplies the open image of an inner parameter ball, hence the
required separation from the rest of the original sphere.  No assertion
of local flatness in the ambient three-space is an input.

Prepared for independent compilation.
-/

noncomputable section
open Set Topology Metric
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingOriginalInnerDiskBall

open R148ActualEuclideanBoundarySphere
open BingOriginalDiskExteriorObstacle (originalDiskCore)
open BingOriginalDeletedDiskKernel (incl)

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

abbrev Space2 := EuclideanSpace ℝ (Fin 2)
abbrev SourceDisk := BingLocalDiskNeighborhoodKernel.SourceDisk

local instance : Fact (Module.finrank ℝ Space3 = 2 + 1) := ⟨by simp [Space3]⟩

def diskExtension (p : C(SourceDisk, StandardSphere)) : C(Space2, StandardSphere) :=
  p.comp BingLocalDiskNeighborhoodKernel.diskClamp

def physicalDiskExtension (p : C(SourceDisk, StandardSphere)) : C(Space2, Space3) :=
  boundaryEmbedding.comp (diskExtension p)

theorem diskExtension_apply (p : C(SourceDisk, StandardSphere)) (x : SourceDisk) :
    diskExtension p (x : Space2) = p x := by
  change p (BingLocalDiskNeighborhoodKernel.diskClamp (x : Space2)) = p x
  rw [BingLocalDiskNeighborhoodKernel.diskClamp_apply]

theorem diskExtension_injOn (p : C(SourceDisk, StandardSphere)) (hp : IsEmbedding p) :
    InjOn (diskExtension p) (closedBall (0 : Space2) 1) := by
  intro x hx y hy hxy
  have h : p ⟨x, hx⟩ = p ⟨y, hy⟩ := by
    exact (diskExtension_apply p ⟨x, hx⟩).symm.trans
      (hxy.trans (diskExtension_apply p ⟨y, hy⟩))
  exact congrArg Subtype.val (hp.injective h)

theorem physical_image_closedBall (p : C(SourceDisk, StandardSphere))
    {r : ℝ} (hr : r ≤ 1) :
    physicalDiskExtension p '' closedBall (0 : Space2) r = originalDiskCore p r := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    let q : SourceDisk := ⟨x, closedBall_subset_closedBall hr hx⟩
    refine ⟨q, ?_, ?_⟩
    · change ‖x‖ ≤ r
      simpa only [mem_closedBall, dist_zero_right] using hx
    · change boundaryEmbedding (p q) = boundaryEmbedding (diskExtension p (q : Space2))
      rw [diskExtension_apply]
  · rintro ⟨q, hq, rfl⟩
    refine ⟨q.val, ?_, ?_⟩
    · simpa only [Set.mem_setOf_eq, mem_closedBall, dist_zero_right] using hq
    · change boundaryEmbedding (diskExtension p (q : Space2)) = boundaryEmbedding (p q)
      rw [diskExtension_apply]

def scaledParameter (p : C(SourceDisk, StandardSphere)) (b : ℝ) :
    C(SourceDisk, StandardSphere) :=
  ⟨fun x => diskExtension p (b • (x : Space2)),
    by
      have hc : Continuous (fun x : SourceDisk => b • (x : Space2)) :=
        by fun_prop
      exact (diskExtension p).continuous.comp hc⟩

private theorem scaled_mem_unit (b : ℝ) (hb : 0 ≤ b) (hb1 : b ≤ 1) (x : SourceDisk) :
    b • (x : Space2) ∈ closedBall (0 : Space2) 1 := by
  have hx : ‖(x : Space2)‖ ≤ 1 := by
    simpa only [mem_closedBall, dist_zero_right] using x.property
  apply mem_closedBall.mpr
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
  exact (mul_le_mul_of_nonneg_left hx hb).trans (by simpa using hb1)

theorem scaledParameter_embedding (p : C(SourceDisk, StandardSphere)) (hp : IsEmbedding p)
    {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) : IsEmbedding (scaledParameter p b) := by
  apply (scaledParameter p b).continuous.isClosedEmbedding _ |>.isEmbedding
  intro x y hxy
  have h := diskExtension_injOn p hp
    (scaled_mem_unit b hb.le hb1 x) (scaled_mem_unit b hb.le hb1 y) hxy
  apply Subtype.ext
  simpa [smul_smul, hb.ne'] using congrArg (fun z : Space2 => b⁻¹ • z) h

theorem scaledParameter_range (p : C(SourceDisk, StandardSphere))
    {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    range (boundaryEmbedding.comp (scaledParameter p b)) = originalDiskCore p b := by
  rw [← physical_image_closedBall p hb1]
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨b • (q : Space2), ?_, rfl⟩
    have hq : ‖(q : Space2)‖ ≤ 1 := by
      simpa only [mem_closedBall, dist_zero_right] using q.property
    simpa only [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hb, mul_one] using mul_le_mul_of_nonneg_left hq hb.le
  · rintro ⟨x, hx, rfl⟩
    have hx' : ‖x‖ ≤ b := by simpa only [mem_closedBall, dist_zero_right] using hx
    have hu : b⁻¹ • x ∈ closedBall (0 : Space2) 1 := by
      simpa [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hb), abs_of_pos hb, hb.ne'] using
        mul_le_mul_of_nonneg_left hx' (inv_pos.mpr hb).le
    refine ⟨⟨b⁻¹ • x, hu⟩, ?_⟩
    change physicalDiskExtension p (b • (b⁻¹ • x)) = physicalDiskExtension p x
    simp [smul_smul, hb.ne']

/-- The arbitrary disk embedding has an open image on every source ball
strictly inside its unit disk; this is a two-dimensional source theorem. -/
theorem inner_parameter_image_isOpen (p : C(SourceDisk, StandardSphere)) (hp : IsEmbedding p)
    {b : ℝ} (hb1 : b ≤ 1) : IsOpen (diskExtension p '' ball (0 : Space2) b) := by
  let f : ↥(ball (0 : Space2) b) → StandardSphere := fun x => diskExtension p x.val
  have hc : Continuous f := (diskExtension p).continuous.comp continuous_subtype_val
  have hi : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact diskExtension_injOn p hp
      (closedBall_subset_closedBall hb1 (ball_subset_closedBall x.property))
      (closedBall_subset_closedBall hb1 (ball_subset_closedBall y.property)) h
  have h := isOpen_range_of_isOpen_of_continuous_injective_real
    (modelWithCornersSelf ℝ Space2) isOpen_ball f hc hi
  have heq : range f = diskExtension p '' ball (0 : Space2) b := by
    ext s
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  rwa [heq] at h

/-- The uniform deleted-neighborhood kernel for any strictly trimmed
embedded original parameter disk. -/
theorem original_inner_disk_deleted_kernel
    (p : C(SourceDisk, StandardSphere)) (hp : IsEmbedding p)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {W : Set Space3} (hW : IsOpen W) (hAW : originalDiskCore p r ⊆ W) :
    ∃ (V : Set Space3) (hVW : V ⊆ W), IsOpen V ∧ originalDiskCore p r ⊆ V ∧
      ∀ x : ↥(V \ originalDiskCore p r), ∀ g : FundamentalGroup ↥(V \ originalDiskCore p r) x,
        FundamentalGroup.map (incl (sdiff_subset_sdiff_left hVW)) x g = 1 := by
  let f := physicalDiskExtension p
  have hf : Continuous f := f.continuous
  have hfr := physical_image_closedBall p hr1.le
  obtain ⟨b₀, hrb₀, hb₀W⟩ := BingOriginalChartDiskKernel.exists_larger_source_disk hr
    (hW.preimage hf) (fun x hx => hAW (hfr.subset ⟨x, hx, rfl⟩))
  let b := min b₀ ((r + 1) / 2)
  have hrb : r < b := lt_min hrb₀ (by linarith)
  have hb : 0 < b := hr.trans hrb
  have hb1 : b < 1 := (min_le_right b₀ ((r + 1) / 2)).trans_lt (by linarith)
  have hfb := physical_image_closedBall p hb1.le
  have hfi : InjOn f (closedBall (0 : Space2) b) := by
    intro x hx y hy hxy
    apply diskExtension_injOn p hp (closedBall_subset_closedBall hb1.le hx)
      (closedBall_subset_closedBall hb1.le hy)
    exact boundaryEmbedding_injective hxy
  have hRim : IsPathConnected (originalDiskCore p b \ originalDiskCore p r) := by
    rw [← hfb, ← hfr, ← hfi.image_sdiff_subset (closedBall_subset_closedBall hrb.le)]
    exact (BingOriginalChartDiskKernel.planar_rim_path_connected hr hrb).image hf
  let G : Set StandardSphere := diskExtension p '' ball (0 : Space2) b
  have hGo : IsOpen G := inner_parameter_image_isOpen p hp hb1.le
  have hclosed : IsClosed (boundaryEmbedding '' Gᶜ) :=
    (hGo.isClosed_compl.isCompact.image boundaryEmbedding.continuous).isClosed
  have houtside : euclideanBoundary \ originalDiskCore p b ⊆ boundaryEmbedding '' Gᶜ := by
    rintro z ⟨hz, hn⟩
    obtain ⟨s, rfl⟩ := boundaryEmbedding_range.symm.subset hz
    refine ⟨s, ?_, rfl⟩
    rintro ⟨x, hx, hxs⟩
    apply hn
    apply hfb.subset
    exact ⟨x, ball_subset_closedBall hx, congrArg boundaryEmbedding hxs⟩
  have hAway : Disjoint (originalDiskCore p r)
      (closure (euclideanBoundary \ originalDiskCore p b)) := by
    apply disjoint_left.mpr
    rintro z ⟨q, hq, rfl⟩ hz
    change ‖(q : Space2)‖ ≤ r at hq
    obtain ⟨s, hs, he⟩ := closure_minimal houtside hclosed hz
    have hsp : s = p q := boundaryEmbedding_injective he
    apply hs
    refine ⟨q.val, ?_, ?_⟩
    · exact mem_ball.mpr (by simpa only [dist_zero_right] using hq.trans_lt hrb)
    · exact (diskExtension_apply p q).trans hsp.symm
  have hAD : originalDiskCore p r ⊆ originalDiskCore p b := by
    apply image_mono
    intro x hx
    exact (show ‖(x : Space2)‖ ≤ r from hx).trans hrb.le
  have hDW : originalDiskCore p b ⊆ W := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := hfb.symm.subset hz
    exact hb₀W (closedBall_subset_closedBall (min_le_left _ _) hx)
  have heq := scaledParameter_range p hb hb1.le
  apply BingOriginalDeletedDiskKernel.original_deleted_kernel_of_parameter_rim
    (scaledParameter p b) (scaledParameter_embedding p hp hb hb1.le)
    (originalDiskCore p r) (BingOriginalDiskExteriorObstacle.originalDiskCore_isCompact p r).isClosed
  · rwa [heq]
  · rwa [heq]
  · rwa [heq]
  · exact hW
  · rwa [heq]

/-- A genuine PL three-ball neighborhood of an arbitrary original
embedded disk core.  All side kernels, exterior obstacles, surface
compression and bounded-side containment are produced internally. -/
theorem original_inner_disk_pl_ball
    (p : C(SourceDisk, StandardSphere)) (hp : IsEmbedding p)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {W : Set Space3} (hW : IsOpen W) (hAW : originalDiskCore p r ⊆ W) :
    ∃ B : Set Space3, IsPLBall 3 B ∧ originalDiskCore p r ⊆ interior B ∧ B ⊆ W := by
  have hA := BingOriginalDiskExteriorObstacle.originalDiskCore_isCompact p r
  have hconn : IsConnected (originalDiskCore p r) := by
    rw [← physical_image_closedBall p hr1.le]
    exact (isConnected_closedBall hr.le).image _ (physicalDiskExtension p).continuous.continuousOn
  obtain ⟨T, hT, hcT, huT, hd, hout⟩ :=
    BingOriginalDiskExteriorObstacle.original_disk_core_exterior_obstacle p hp hr1 hW hAW
  have hAT : originalDiskCore p r ⊆ Tᶜ := fun _ hx => disjoint_left.mp hd hx
  obtain ⟨V, hVT, hV, hAV, hk⟩ :=
    original_inner_disk_deleted_kernel p hp hr hr1 hT.isOpen_compl hAT
  obtain ⟨B, hB, hAB, hBT⟩ := BingPatchBallCompression.plBall_of_punctured_kernel
    hA hconn hT hcT huT hd hV hAV hVT hk
  refine ⟨B, hB, hAB, ?_⟩
  intro x hx
  by_contra hn
  exact hBT hx (hout hn)

end RauzyN4.BingOriginalInnerDiskBall

end
end OriginBingOriginalInnerDiskBall

section OriginBingOriginalFiniteDiskBalls

noncomputable section

open Set Topology Metric
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingOriginalFiniteDiskBalls

open R148ActualEuclideanBoundarySphere BingOriginalChartDiskKernel

set_option autoImplicit false
set_option Elab.async false

/-- Separate a finite family in strict distance neighborhoods, inside the
prescribed open sets and outside the common closed obstacle. -/
theorem exists_pairwise_open_rooms {E ι : Type*} [MetricSpace E] [Finite ι]
    (A W : ι → Set E) (Q : Set E) (hQ : IsClosed Q)
    (hA : ∀ i, IsClosed (A i)) (hne : ∀ i, (A i).Nonempty)
    (hd : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hW : ∀ i, IsOpen (W i)) (haW : ∀ i, A i ⊆ W i)
    (haQ : ∀ i, Disjoint (A i) Q) :
    ∃ O : ι → Set E, (∀ i, IsOpen (O i) ∧ A i ⊆ O i ∧ O i ⊆ W i \ Q) ∧
      Pairwise (fun i j => Disjoint (O i) (O j)) := by
  classical
  let O : ι → Set E := fun i => (W i \ Q) ∩
    ⋂ j : {j : ι // j ≠ i}, {x | infDist x (A i) < infDist x (A j.1)}
  refine ⟨O,?_,?_⟩
  · intro i
    refine ⟨((hW i).sdiff hQ).inter (isOpen_iInter_of_finite (fun j =>
      isOpen_lt (continuous_infDist_pt (A i)) (continuous_infDist_pt (A j.1)))),?_,
      fun _ hx => hx.1⟩
    intro x hx
    refine ⟨⟨haW i hx,disjoint_left.mp (haQ i) hx⟩,mem_iInter.mpr ?_⟩
    intro j
    change infDist x (A i) < infDist x (A j.1)
    rw [infDist_zero_of_mem hx]
    exact ((hA j.1).notMem_iff_infDist_pos (hne j.1)).mp
      (disjoint_left.mp (hd j.property.symm) hx)
  · intro i j hij
    apply disjoint_left.mpr
    intro x hxi hxj
    have h₁ : infDist x (A i) < infDist x (A j) := mem_iInter.mp hxi.2 ⟨j,hij.symm⟩
    have h₂ : infDist x (A j) < infDist x (A i) := mem_iInter.mp hxj.2 ⟨i,hij⟩
    exact (lt_asymm h₁ h₂)

/-- Actual simultaneous PL balls for disjoint original-sphere chart disks.
Target neighborhoods may overlap.  A prescribed common protected closed
set is avoided by the entire closed balls. -/
theorem exists_pairwise_original_chart_disk_pl_balls {ι : Type*} [Finite ι]
    (φ : ι → Space2 → StandardSphere) (hφ : ∀ i, IsOpenEmbedding (φ i))
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) (W : ι → Set Space3)
    (Q : Set Space3) (hQ : IsClosed Q)
    (hd : Pairwise fun i j => Disjoint (chartDisk (φ i) (r i)) (chartDisk (φ j) (r j)))
    (hW : ∀ i, IsOpen (W i)) (hAW : ∀ i, chartDisk (φ i) (r i) ⊆ W i)
    (hAQ : ∀ i, Disjoint (chartDisk (φ i) (r i)) Q) :
    ∃ B : ι → Set Space3,
      (∀ i, IsPLBall 3 (B i) ∧ chartDisk (φ i) (r i) ⊆ interior (B i) ∧ B i ⊆ W i \ Q) ∧
      Pairwise (fun i j => Disjoint (B i) (B j)) := by
  classical
  let A : ι → Set Space3 := fun i => chartDisk (φ i) (r i)
  have hA (i : ι) : IsClosed (A i) :=
    ((isCompact_closedBall (0 : Space2) (r i)).image
      (boundaryEmbedding.continuous.comp (hφ i).continuous)).isClosed
  have hn (i : ι) : (A i).Nonempty :=
    ⟨boundaryEmbedding (φ i 0),0,mem_closedBall_self (hr i).le,rfl⟩
  obtain ⟨O,hO,hdO⟩ := exists_pairwise_open_rooms A W Q hQ hA hn hd hW hAW hAQ
  choose B hB hAB hBO using fun i =>
    chart_disk_pl_ball (φ i) (hφ i) (hr i) (hO i).1 (hO i).2.1
  refine ⟨B,fun i => ⟨hB i,hAB i,(hBO i).trans (hO i).2.2⟩,?_⟩
  intro i j hij
  exact (hdO hij).mono (hBO i) (hBO j)

/-- In particular the finite producer works for any independently given
embedded parameter disks and strictly trimmed cores on the original sphere. -/
theorem exists_pairwise_original_inner_disk_pl_balls {ι : Type*} [Finite ι]
    (p : ι → C(SourceDisk, StandardSphere)) (hp : ∀ i, IsEmbedding (p i))
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (W : ι → Set Space3)
    (Q : Set Space3) (hQ : IsClosed Q)
    (hd : Pairwise fun i j => Disjoint
      (BingOriginalDiskExteriorObstacle.originalDiskCore (p i) (r i))
      (BingOriginalDiskExteriorObstacle.originalDiskCore (p j) (r j)))
    (hW : ∀ i, IsOpen (W i))
    (hAW : ∀ i, BingOriginalDiskExteriorObstacle.originalDiskCore (p i) (r i) ⊆ W i)
    (hAQ : ∀ i, Disjoint (BingOriginalDiskExteriorObstacle.originalDiskCore (p i) (r i)) Q) :
    ∃ B : ι → Set Space3,
      (∀ i, IsPLBall 3 (B i) ∧
        BingOriginalDiskExteriorObstacle.originalDiskCore (p i) (r i) ⊆ interior (B i) ∧
        B i ⊆ W i \ Q) ∧ Pairwise (fun i j => Disjoint (B i) (B j)) := by
  classical
  let A : ι → Set Space3 := fun i => BingOriginalDiskExteriorObstacle.originalDiskCore (p i) (r i)
  have hA (i : ι) : IsClosed (A i) :=
    (BingOriginalDiskExteriorObstacle.originalDiskCore_isCompact (p i) (r i)).isClosed
  let o : SourceDisk := ⟨0,mem_closedBall_self zero_le_one⟩
  have hn (i : ι) : (A i).Nonempty := by
    refine ⟨boundaryEmbedding (p i o),o,?_,rfl⟩
    change ‖(0 : Space2)‖ ≤ r i
    simpa using (hr i).le
  obtain ⟨O,hO,hdO⟩ := exists_pairwise_open_rooms A W Q hQ hA hn hd hW hAW hAQ
  choose B hB hAB hBO using fun i =>
    BingOriginalInnerDiskBall.original_inner_disk_pl_ball (p i) (hp i) (hr i) (hr1 i)
      (hO i).1 (hO i).2.1
  refine ⟨B,fun i => ⟨hB i,hAB i,(hBO i).trans (hO i).2.2⟩,?_⟩
  intro i j hij
  exact (hdO hij).mono (hBO i) (hBO j)

end RauzyN4.BingOriginalFiniteDiskBalls

end
end OriginBingOriginalFiniteDiskBalls

section OriginBingIntrinsicTerminal

/-!
Exact consumers for the ORIGINAL intrinsic closed-three-ball goal.

These theorems do not produce a sphere-injective chain or a compatible
boundary extension.  Their displayed hypotheses remain proof obligations.
No ambient straightening or exterior normal-control hypothesis is used.
-/

noncomputable section
open Set Metric Topology

namespace RauzyN4.BingIntrinsicTerminal

open BingOriginalCompactReduction BingInteriorCoreOriginal
open R148ActualEuclideanBoundarySphere R148ActualSphereCompactification
open TetranacciFixedWord

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

/-- A held original chain whose actual limit is injective on the source
sphere yields the exact original intrinsic closed-three-ball goal. -/
theorem closed_ball_of_chain_sphere_injective
    (C : OriginalChain) (held : FixedInteriorCores C)
    (hs : InjOn C.limit (sphere (0 : Space3) 1)) :
    Goals.ClosedThreeBall := by
  obtain ⟨h⟩ := C.intrinsic_ball_of_injOn
    ((intrinsic_injective_iff_sphere C held).mpr hs)
  rw [closure_projectedPrefixes_eq_planeTile] at h
  exact ⟨h.symm.trans OriginalBallSide.planeTileOriginalHomeomorph⟩

/-- The principal remaining producer statement can be consumed without
requiring general Bing straightening or ambient injectivity. -/
theorem closed_ball_of_exists_chain_sphere_injective
    (producer : ∃ C : OriginalChain, FixedInteriorCores C ∧
      InjOn C.limit (sphere (0 : Space3) 1)) :
    Goals.ClosedThreeBall := by
  obtain ⟨C, held, hs⟩ := producer
  exact closed_ball_of_chain_sphere_injective C held hs

/-- A compatible extension of an open-ball parameterization of the actual
Inside suffices.  The extension agrees pointwise, at the SAME standard
sphere parameter, with the already constructed original boundaryEmbedding.

The existence of such h and f is NOT asserted.  In particular the existing
arbitrary Inside ≃ R³ theorem is not treated as giving this extension. -/
theorem closed_ball_of_compatible_boundary_extension
    (h : ↥(ball (0 : Space3) 1) ≃ₜ euclideanInside)
    (f : C(↥(closedBall (0 : Space3) 1), Space3))
    (inner : ∀ x : ↥(ball (0 : Space3) 1),
      f ⟨x.val, ball_subset_closedBall x.property⟩ = (h x).val)
    (boundary : ∀ p : StandardSphere,
      f ⟨p.val, sphere_subset_closedBall p.property⟩ = boundaryEmbedding p) :
    Goals.ClosedThreeBall := by
  let B := closedBall (0 : Space3) 1
  have split (x : B) :
      x.val ∈ ball (0 : Space3) 1 ∨ x.val ∈ sphere (0 : Space3) 1 := by
    by_cases hx : x.val ∈ ball (0 : Space3) 1
    · exact Or.inl hx
    · exact Or.inr (closedBall_sdiff_ball.subset ⟨x.property, hx⟩)
  have inner_eq (x : B) (hx : x.val ∈ ball (0 : Space3) 1) :
      f x = (h ⟨x.val, hx⟩).val := inner ⟨x.val, hx⟩
  have boundary_eq (x : B) (hx : x.val ∈ sphere (0 : Space3) 1) :
      f x = boundaryEmbedding ⟨x.val, hx⟩ := boundary ⟨x.val, hx⟩
  have inner_mem (x : B) (hx : x.val ∈ ball (0 : Space3) 1) :
      f x ∈ euclideanInside := by
    rw [inner_eq x hx]
    exact (h ⟨x.val, hx⟩).property
  have boundary_mem (x : B) (hx : x.val ∈ sphere (0 : Space3) 1) :
      f x ∈ euclideanBoundary := by
    rw [boundary_eq x hx]
    exact boundaryEmbedding_range.subset ⟨(⟨x.val, hx⟩ : StandardSphere), rfl⟩
  have boundary_not_inside (x : B) (hx : x.val ∈ sphere (0 : Space3) 1) :
      f x ∉ euclideanInside := by
    have hfr := boundary_mem x hx
    rw [euclideanBoundary_eq_frontier] at hfr
    intro hi
    exact hfr.2 (euclideanInside_eq_interior ▸ hi)
  have in_tile (x : B) : f x ∈ euclideanTile := by
    rcases split x with hx | hx
    · exact euclideanInside_union_boundary.subset (Or.inl (inner_mem x hx))
    · exact euclideanInside_union_boundary.subset (Or.inr (boundary_mem x hx))
  have inj : Function.Injective (fun x : B => f x) := by
    intro x y hxy
    change f x = f y at hxy
    rcases split x with hx | hx <;> rcases split y with hy | hy
    · apply Subtype.ext
      have hh : h ⟨x.val, hx⟩ = h ⟨y.val, hy⟩ :=
        Subtype.ext ((inner_eq x hx).symm.trans (hxy.trans (inner_eq y hy)))
      exact congrArg (fun z : ↥(ball (0 : Space3) 1) => z.val) (h.injective hh)
    · exact False.elim (boundary_not_inside y hy (by rw [← hxy]; exact inner_mem x hx))
    · exact False.elim (boundary_not_inside x hx (by rw [hxy]; exact inner_mem y hy))
    · apply Subtype.ext
      have hh : boundaryEmbedding ⟨x.val, hx⟩ = boundaryEmbedding ⟨y.val, hy⟩ :=
        (boundary_eq x hx).symm.trans (hxy.trans (boundary_eq y hy))
      exact congrArg (fun z : StandardSphere => z.val) (boundaryEmbedding_injective hh)
  let g : B → euclideanTile := fun x => ⟨f x, in_tile x⟩
  have hg : Continuous g := f.continuous.subtype_mk _
  have bg : Function.Bijective g := by
    constructor
    · intro x y hxy
      exact inj (congrArg Subtype.val hxy)
    · rintro ⟨y, hy⟩
      rcases euclideanInside_union_boundary.symm.subset hy with hi | hb
      · obtain ⟨x, hx⟩ := h.surjective ⟨y, hi⟩
        refine ⟨⟨x.val, ball_subset_closedBall x.property⟩, Subtype.ext ?_⟩
        change f ⟨x.val, ball_subset_closedBall x.property⟩ = y
        exact (inner x).trans (congrArg Subtype.val hx)
      · obtain ⟨p, hp⟩ := boundaryEmbedding_range.symm.subset hb
        refine ⟨⟨p.val, sphere_subset_closedBall p.property⟩, Subtype.ext ?_⟩
        change f ⟨p.val, sphere_subset_closedBall p.property⟩ = y
        exact (boundary p).trans hp
  letI : CompactSpace B :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Space3) 1)
  let H : B ≃ₜ euclideanTile :=
    IsHomeomorph.homeomorph g (isHomeomorph_iff_continuous_bijective.mpr ⟨hg, bg⟩)
  exact ⟨(H.trans (planeEuclideanHomeomorph.image (planeTranslate 0)).symm).trans
    OriginalBallSide.planeTileOriginalHomeomorph⟩

end RauzyN4.BingIntrinsicTerminal

end
end OriginBingIntrinsicTerminal
