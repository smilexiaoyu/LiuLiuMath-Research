import RauzyN4.PinnedLoopCompatible

/-!
Finite polyhedral surface maps for the relative normal-position construction.
The domain is a compact regular closed polyhedron in the actual source plane.
In particular it may be an annulus.  No PL disk or filling is included.
-/

noncomputable section
open Set Topology Classical Metric
open scoped Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularNormalization

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

universe u

structure SurfaceDomain (P : Set (EuclideanSpace ℝ (Fin 2))) : Prop where
  isPolyhedron : IsPolyhedron P
  closure_interior : closure (interior P) = P

structure FiniteSurfaceMap (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] where
  domain : Set (EuclideanSpace ℝ (Fin 2))
  domainData : SurfaceDomain domain
  toFun : EuclideanSpace ℝ (Fin 2) → M
  isPLOn : IsPLOn 2 3 toFun domain

instance {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] :
    CoeFun (FiniteSurfaceMap M) (fun _ => EuclideanSpace ℝ (Fin 2) → M) :=
  ⟨FiniteSurfaceMap.toFun⟩

namespace FiniteSurfaceMap

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

theorem continuousOn (D : FiniteSurfaceMap M) : ContinuousOn D D.domain :=
  fun x hx => (D.isPLOn x hx).continuousWithinAt

theorem frontier_subset_domain (D : FiniteSurfaceMap M) :
    frontier D.domain ⊆ D.domain :=
  D.domainData.isPolyhedron.isClosed.frontier_subset

def boundary (D : FiniteSurfaceMap M) : C(frontier D.domain, M) where
  toFun x := D x
  continuous_toFun := continuousOn_iff_continuous_domRestrict.mp
    (D.continuousOn.mono D.frontier_subset_domain)

@[simp] theorem boundary_apply (D : FiniteSurfaceMap M) (x : frontier D.domain) :
    D.boundary x = D x := rfl

theorem isCompact_doublePointSet [T2Space M] (D : FiniteSurfaceMap M)
    (hloc : ∀ x ∈ D.domain, ∃ U ∈ 𝓝[D.domain] x, Set.InjOn D U) :
    IsCompact (doublePointSet D D.domain) :=
  isCompact_doublePointSet_of_isLocallyInjective D.domainData.isPolyhedron.isCompact
    D.continuousOn (Covering.isLocallyInjective_domRestrict_iff.mpr hloc)

/-- The source carrier is produced from the given finite surface, including
all of its intrinsic boundary components. -/
def ofComplex
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K)
    (f : EuclideanSpace ℝ (Fin 2) → M) (hf : IsPLOn 2 3 f K.space) :
    FiniteSurfaceMap M where
  domain := K.space
  domainData := ⟨isPolyhedron_space K, le_antisymm
    ((closure_mono interior_subset).trans (isPolyhedron_space K).isClosed.closure_subset)
    (hK.subset_closure_interior_space (by simp))⟩
  toFun := f
  isPLOn := hf

end FiniteSurfaceMap

section Ambient

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

theorem FiniteSurfaceMap.isPiecewiseAffineWithinAt_chart_comp (D : FiniteSurfaceMap M)
    {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (hec : ec ∈ (plGroupoid 3).maximalAtlas M) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ D.domain) (hxs : D x ∈ ec.source) :
    IsPiecewiseAffineWithinAt (fun y => ec (D y)) (D.domain ∩ ⇑D ⁻¹' ec.source) x := by
  obtain ⟨hcont, hpl⟩ := D.isPLOn x hx
  set c := chartAt (EuclideanSpace ℝ (Fin 3)) (D x)
  have hcoord : IsPiecewiseAffineWithinAt (⇑c ∘ ⇑D) D.domain x := hpl
  have hT : c.symm ≫ₕ ec ∈ plGroupoid 3 :=
    StructureGroupoid.compatible_of_mem_maximalAtlas_right hec
  have hTpl := (mem_plGroupoid_iff.mp hT).1
  have hDxc : D x ∈ c.source := mem_chart_source _ _
  have hmem : c (D x) ∈ (c.symm ≫ₕ ec).source := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    refine ⟨c.map_source hDxc, ?_⟩
    rw [mem_preimage, c.left_inv hDxc]
    exact hxs
  have hcomp := IsPiecewiseAffineWithinAt.comp (f := ⇑c ∘ ⇑D) (x := x) (hTpl (c (D x)) hmem)
    hcoord
  obtain ⟨W, hWo, hxW, hWsub⟩ :=
    mem_nhdsWithin.mp (hcont.preimage_mem_nhdsWithin (c.open_source.mem_nhds hDxc))
  have hset : (D.domain ∩ (⇑c ∘ ⇑D) ⁻¹' (c.symm ≫ₕ ec).source) ∩ W =
      (D.domain ∩ ⇑D ⁻¹' ec.source) ∩ W := by
    ext y
    constructor
    · rintro ⟨⟨hyD, hyT⟩, hyW⟩
      have hyc : D y ∈ c.source := hWsub ⟨hyW, hyD⟩
      refine ⟨⟨hyD, ?_⟩, hyW⟩
      rw [mem_preimage, Function.comp_apply, OpenPartialHomeomorph.trans_source,
        OpenPartialHomeomorph.symm_source] at hyT
      have h2 := hyT.2
      rw [mem_preimage, c.left_inv hyc] at h2
      exact h2
    · rintro ⟨⟨hyD, hyE⟩, hyW⟩
      have hyc : D y ∈ c.source := hWsub ⟨hyW, hyD⟩
      refine ⟨⟨hyD, ?_⟩, hyW⟩
      rw [mem_preimage, Function.comp_apply, OpenPartialHomeomorph.trans_source,
        OpenPartialHomeomorph.symm_source]
      refine ⟨c.map_source hyc, ?_⟩
      rw [mem_preimage, c.left_inv hyc]
      exact hyE
  have h1 := hcomp.inter_of_mem_nhds (hWo.mem_nhds hxW)
  rw [hset] at h1
  refine (h1.congr ?_).of_inter_of_mem_nhds (hWo.mem_nhds hxW)
  rintro y ⟨⟨hyD, -⟩, hyW⟩
  have hyc : D y ∈ c.source := hWsub ⟨hyW, hyD⟩
  simp only [Function.comp_apply, OpenPartialHomeomorph.coe_trans, c.left_inv hyc]

theorem FiniteSurfaceMap.isPiecewiseAffineOn_chart_comp (D : FiniteSurfaceMap M)
    {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (hec : ec ∈ (plGroupoid 3).maximalAtlas M) {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : IsPolyhedron P) (hPD : P ⊆ D.domain) (hPs : P ⊆ ⇑D ⁻¹' ec.source) :
    IsPiecewiseAffineOn (fun y => ec (D y)) P := fun _ hx =>
  (D.isPiecewiseAffineWithinAt_chart_comp hec (hPD hx) (hPs hx)).mono_of_isPolyhedron hP
    fun _ hy => ⟨hPD hy, hPs hy⟩

end Ambient


end RauzyN4.AnnularNormalization
