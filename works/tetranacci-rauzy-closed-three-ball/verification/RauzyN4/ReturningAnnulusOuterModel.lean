import RauzyN4.PlanarAnnulusSource
import RauzyN4.ReturningAnnulusFrontier
import RauzyN4.FiniteSurfaceMap
import RauzyN4.ReturningArcFiberReindex

/-!
Relocate an arbitrary marked planar annulus to a pure source model
whose early circle is the outer boundary of a disk.  The original
early circle is allowed to be the geometric inner circle.  Only the
annular source is sent to the original target map; the auxiliary cap
is used solely to construct source coordinates.
-/

noncomputable section
open Set Topology Classical
open scoped Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ReturningAnnulusOuterModel

open RauzyN4.ReturningAnnulusSource RauzyN4.AnnularNormalization
open RauzyN4.ReturningAnnulusFrontier RauzyN4.ReturningArcFiberReindex

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

universe u
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem boundaryComplex_eq_canonical
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : DecidableEq F) (n : ℕ) (K : Geometry.SimplicialComplex ℝ F) :
    @boundaryComplex F _ _ d n K = @boundaryComplex F _ _ (Classical.decEq F) n K := by
  exact congrArg (fun d' : DecidableEq F => @boundaryComplex F _ _ d' n K)
    (Subsingleton.elim d (Classical.decEq F))

theorem early_subset_annulus : early ⊆ annulus := by
  rintro x ⟨hx, ht⟩
  refine ⟨hx, ?_⟩
  rw [ht]
  exact ⟨le_rfl, zero_le_one⟩

theorem late_subset_annulus : late ⊆ annulus := by
  rintro x ⟨hx, ht⟩
  refine ⟨hx, ?_⟩
  rw [ht]
  exact ⟨zero_le_one, le_rfl⟩

theorem annulus_isPolyhedron : IsPolyhedron annulus := by
  let J := simplexBoundary (stdVertices 1) (stdVertices_affineIndependent 1)
  letI : Finite J.faces := (simplexBoundary_faces_finite _ _).to_subtype
  have hJ : J.space = circle := simplexBoundary_stdVertices_space 1
  change IsPolyhedron (circle ×ˢ Icc (0 : ℝ) 1)
  rw [← hJ]
  exact (isPolyhedron_space J).prod isHPolytope_Icc.isPolyhedron

theorem late_isPolyhedron : IsPolyhedron late := by
  let J := simplexBoundary (stdVertices 1) (stdVertices_affineIndependent 1)
  letI : Finite J.faces := (simplexBoundary_faces_finite _ _).to_subtype
  have hJ : J.space = circle := simplexBoundary_stdVertices_space 1
  change IsPolyhedron (circle ×ˢ ({1} : Set ℝ))
  rw [← hJ]
  exact (isPolyhedron_space J).prod (isHPolytope_singleton (1 : ℝ)).isPolyhedron

theorem surfaceDomain_of_standard_annulus {P : Set Plane} {κ : Source → Plane}
    (hκ : IsPLHomeomorphOn κ annulus P) : SurfaceDomain P := by
  have hP : IsPolyhedron P := by
    rw [← hκ.image_eq]
    exact annulus_isPolyhedron.image_of_isPiecewiseAffineOn
      hκ.isPiecewiseAffineOn hκ.bijOn.injOn
  obtain ⟨K, hKfin, hKspace⟩ := hP.exists_simplicialComplex
  letI : Finite K.faces := hKfin.to_subtype
  have hκK : IsPLHomeomorphOn κ annulus K.space := hKspace.symm ▸ hκ
  have hK := (PlanarAnnulusSource.finite_manifold_and_boundary_of_standard_annulus K hκK).1
  refine ⟨hP, ?_⟩
  rw [← hKspace]
  exact le_antisymm
    ((closure_mono interior_subset).trans (isPolyhedron_space K).isClosed.closure_subset)
    (hK.subset_closure_interior_space (by simp))

theorem frontier_of_standard_annulus {P : Set Plane} {κ : Source → Plane}
    (hκ : IsPLHomeomorphOn κ annulus P) : frontier P = κ '' (early ∪ late) := by
  obtain ⟨K, hKfin, hKspace⟩ := (surfaceDomain_of_standard_annulus hκ).isPolyhedron.exists_simplicialComplex
  letI : Finite K.faces := hKfin.to_subtype
  have hκK : IsPLHomeomorphOn κ annulus K.space := hKspace.symm ▸ hκ
  obtain ⟨hK, hKbd⟩ := PlanarAnnulusSource.finite_manifold_and_boundary_of_standard_annulus K hκK
  have hend : stdSimplexBoundary 2 ×ˢ ({0, 1} : Set ℝ) = early ∪ late := by
    ext x
    constructor
    · rintro ⟨hx, h0 | h1⟩
      · exact Or.inl ⟨hx, h0⟩
      · exact Or.inr ⟨hx, h1⟩
    · rintro (⟨hx, h0⟩ | ⟨hx, h1⟩)
      · exact ⟨hx, Or.inl h0⟩
      · exact ⟨hx, Or.inr h1⟩
  have hfront := frontier_space_eq_boundaryComplex_space_of_finrank (by simp) K hK
  simp only [boundaryComplex_eq_canonical] at hfront hKbd
  have hfr := hfront.trans hKbd
  rw [hKspace, hend] at hfr
  exact hfr

structure Data (P : Set Plane) (κ : Source → Plane) where
  full : Set Plane
  domain : Set Plane
  σ : Source → Plane
  toOld : Plane → Plane
  full_ball : IsPLBall 2 full
  domainData : SurfaceDomain domain
  capped_param : IsPLHomeomorphOn σ capped full
  param : IsPLHomeomorphOn σ annulus domain
  early_outer : σ '' early = frontier full
  old_param : IsPLHomeomorphOn κ annulus P
  map : IsPLHomeomorphOn toOld domain P
  pointwise : ∀ p ∈ annulus, toOld (σ p) = κ p

theorem exists_outer_model {P : Set Plane} {κ : Source → Plane}
    (hκ : IsPLHomeomorphOn κ annulus P) : Nonempty (Data P κ) := by
  obtain ⟨r, hr⟩ := capped_disk_and_boundary.1
  obtain ⟨J, σ, hJ, hσ⟩ := exists_planar_coordinates_of_isPLBall_two capped_disk_and_boundary.1
  let Full := closure (Schoenflies.inside J)
  let Z := σ '' annulus
  have hσann : IsPLHomeomorphOn σ annulus Z :=
    hσ.restrict annulus_isPolyhedron (subset_union_right : annulus ⊆ capped)
  have hearly : σ '' early = frontier Full := by
    rw [← capped_disk_and_boundary.2 r hr, ← image_comp]
    exact (hr.trans hσ).image_stdSimplexBoundary
  let μ := κ ∘ Function.invFunOn σ annulus
  have hμ : IsPLHomeomorphOn μ Z P := hσann.symm.trans hκ
  refine ⟨⟨Full, Z, σ, μ, isPLBall_closure_inside_of_isPLSphere_one hJ,
    surfaceDomain_of_standard_annulus hσann, hσ, hσann, hearly, hκ, hμ, ?_⟩⟩
  intro p hp
  change κ (Function.invFunOn σ annulus (σ p)) = κ p
  rw [hσann.bijOn.invOn_invFunOn.1 hp]

namespace Data

variable {P : Set Plane} {κ : Source → Plane} (R : Data P κ)

theorem subset_full : R.domain ⊆ R.full := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := R.param.bijOn.surjOn hx
  exact R.capped_param.bijOn.mapsTo (Or.inr hp)

theorem image_toOld (S : Set Source) (hS : S ⊆ annulus) :
    R.toOld '' (R.σ '' S) = κ '' S := by
  rw [image_image]
  exact image_congr fun p hp => R.pointwise p (hS hp)

theorem frontier_eq : frontier R.domain = R.σ '' (early ∪ late) :=
  frontier_eq_end_images R.full_ball R.capped_param R.param R.early_outer

theorem frontier_image : R.toOld '' frontier R.domain = frontier P := by
  rw [R.frontier_eq, frontier_of_standard_annulus R.old_param]
  exact R.image_toOld _ (union_subset early_subset_annulus late_subset_annulus)

theorem frontier_iff {x : Plane} (hx : x ∈ R.domain) :
    R.toOld x ∈ frontier P ↔ x ∈ frontier R.domain := by
  constructor
  · intro h
    obtain ⟨y, hy, hyx⟩ := R.frontier_image.symm.subset h
    exact (R.map.bijOn.injOn (R.domainData.isPolyhedron.isClosed.frontier_subset hy) hx hyx) ▸ hy
  · intro h
    exact R.frontier_image.subset ⟨x, h, rfl⟩

theorem interior_iff {x : Plane} (hx : x ∈ R.domain) :
    R.toOld x ∈ interior P ↔ x ∈ interior R.domain := by
  rw [mem_interior_iff_notMem_frontier (R.map.bijOn.mapsTo hx),
    mem_interior_iff_notMem_frontier hx]
  exact not_congr (R.frontier_iff hx)

theorem top_ball : IsPLBall 2 (R.σ '' top) := by
  have ht : IsPLBall 2 top :=
    (isPLBall_stdSimplex 2).of_isPLHomeomorphOn
      ((isPLBall_stdSimplex 2).isPolyhedron.isPLHomeomorphOn_prod_const (1 : ℝ))
  exact ht.of_isPLHomeomorphOn (R.capped_param.restrict ht.isPolyhedron subset_union_left)

theorem top_interior : R.σ '' top ⊆ interior R.full := by
  rintro y ⟨p, hp, rfl⟩
  have hy := R.capped_param.bijOn.mapsTo (Or.inl hp : p ∈ capped)
  apply (mem_interior_iff_notMem_frontier hy).mpr
  intro hf
  obtain ⟨q, hq, hqp⟩ := R.early_outer.symm.subset hf
  have hqp' : q = p := R.capped_param.bijOn.injOn
    (Or.inr (early_subset_annulus hq)) (Or.inl hp) hqp
  have hp0 : p.2 = 0 := by rw [← hqp']; exact hq.2
  exact zero_ne_one (hp0.symm.trans hp.2)

theorem domain_eq_punctured :
    R.domain = R.full \ ((R.σ '' top) \ (R.σ '' late)) := by
  have hsrc : annulus = capped \ (top \ late) := by
    ext p
    constructor
    · intro hp
      exact ⟨Or.inr hp, fun h => h.2 ⟨hp.1, h.1.2⟩⟩
    · rintro ⟨ht | ha, hn⟩
      · have hl : p ∈ late := by
          by_contra h
          exact hn ⟨ht, h⟩
        exact late_subset_annulus hl
      · exact ha
  have hlt : late ⊆ top := fun p hp => ⟨hp.1.1, hp.2⟩
  rw [← R.param.image_eq, hsrc,
    R.capped_param.bijOn.injOn.image_sdiff_subset
      (sdiff_subset.trans (subset_union_left : top ⊆ capped)), R.capped_param.image_eq,
    (R.capped_param.bijOn.injOn.mono (subset_union_left : top ⊆ capped)).image_sdiff_subset hlt]

end Data

section ActualMap

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  (D : FiniteSurfaceMap M) {κ : Source → Plane} (R : Data D.domain κ)

def relocate : FiniteSurfaceMap M where
  domain := R.domain
  domainData := R.domainData
  toFun := D ∘ R.toOld
  isPLOn := isPLOn_comp_isPiecewiseAffineOn_of_mapsTo D.isPLOn
    R.map.isPiecewiseAffineOn R.map.bijOn.mapsTo

theorem relocate_pointwise {p : Source} (hp : p ∈ annulus) :
    relocate D R (R.σ p) = D (κ p) := congrArg D (R.pointwise p hp)

theorem relocate_fibers (y : M) :
    ((relocate D R).domain ∩ (⇑(relocate D R)) ⁻¹' {y}).encard =
      (D.domain ∩ (⇑D) ⁻¹' {y}).encard :=
  fiber_encard_eq_of_bijOn R.map.bijOn (fun _ _ => rfl) y

theorem relocate_doublePointSet :
    doublePointSet (relocate D R) (relocate D R).domain = doublePointSet D D.domain :=
  doublePointSet_comp_of_bijOn R.map.bijOn

theorem relocate_image : (relocate D R) '' (relocate D R).domain = D '' D.domain := by
  change (D ∘ R.toOld) '' R.domain = D '' D.domain
  rw [image_comp, R.map.image_eq]

theorem relocate_locallyInjective
    (hloc : ∀ x ∈ D.domain, ∃ U ∈ 𝓝[D.domain] x, InjOn (⇑D) U) :
    ∀ x ∈ (relocate D R).domain,
      ∃ V ∈ 𝓝[(relocate D R).domain] x, InjOn (⇑(relocate D R)) V := by
  intro x hx
  obtain ⟨U, hU, hinj⟩ := hloc (R.toOld x) (R.map.bijOn.mapsTo hx)
  obtain ⟨O, hO, hxO, hOU⟩ := mem_nhdsWithin.mp hU
  refine ⟨R.domain ∩ R.toOld ⁻¹' O, Filter.inter_mem self_mem_nhdsWithin
    ((R.map.isPiecewiseAffineOn.continuousOn x hx).preimage_mem_nhdsWithin
      (hO.mem_nhds hxO)), ?_⟩
  intro a ha b hb hab
  exact R.map.bijOn.injOn ha.1 hb.1
    (hinj (hOU ⟨ha.2, R.map.bijOn.mapsTo ha.1⟩)
      (hOU ⟨hb.2, R.map.bijOn.mapsTo hb.1⟩) hab)

theorem relocate_proper {Bd : Set M}
    (hproper : D.domain ∩ (⇑D) ⁻¹' Bd = frontier D.domain) :
    (relocate D R).domain ∩ (⇑(relocate D R)) ⁻¹' Bd = frontier (relocate D R).domain := by
  change R.domain ∩ (D ∘ R.toOld) ⁻¹' Bd = frontier R.domain
  ext x
  constructor
  · rintro ⟨hx, hxB⟩
    exact (R.frontier_iff hx).mp (hproper.subset ⟨R.map.bijOn.mapsTo hx, hxB⟩)
  · intro hx
    have hxR : x ∈ R.domain := R.domainData.isPolyhedron.isClosed.frontier_subset hx
    exact ⟨hxR, (hproper.symm.subset ((R.frontier_iff hxR).mpr hx)).2⟩

theorem relocate_clean_late
    (hclean : ∀ x ∈ circle, D.domain ∩ (⇑D) ⁻¹' {D (κ (x, 1))} = {κ (x, 1)}) :
    ∀ x ∈ circle,
      (relocate D R).domain ∩ (⇑(relocate D R)) ⁻¹' {relocate D R (R.σ (x, 1))} =
        {R.σ (x, 1)} := by
  intro x hx
  have hxA : (x, (1 : ℝ)) ∈ annulus := ⟨hx, zero_le_one, le_rfl⟩
  have hxR := R.param.bijOn.mapsTo hxA
  ext z
  constructor
  · rintro ⟨hz, hzf⟩
    have hzold : D (R.toOld z) = D (κ (x, 1)) :=
      hzf.trans (relocate_pointwise D R hxA)
    have hzto : R.toOld z = κ (x, 1) :=
      mem_singleton_iff.mp ((hclean x hx).subset ⟨R.map.bijOn.mapsTo hz, hzold⟩)
    exact R.map.bijOn.injOn hz hxR (hzto.trans (R.pointwise _ hxA).symm)
  · intro hz
    have hzx : z = R.σ (x, 1) := mem_singleton_iff.mp hz
    subst z
    exact ⟨hxR, rfl⟩

theorem relocate_normal
    {Bd : Set M}
    (hnormal : ∀ y ∈ doublePointSet D D.domain,
      ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
        HasPLNormalDoubleCrossingAt (e ∘ D) (D.domain ∩ (⇑D) ⁻¹' e.source)
          (e '' (e.source ∩ Bd)) (e y)) :
    ∀ y ∈ doublePointSet (relocate D R) (relocate D R).domain,
      ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
        HasPLNormalDoubleCrossingAt (e ∘ relocate D R)
          ((relocate D R).domain ∩ (⇑(relocate D R)) ⁻¹' e.source)
          (e '' (e.source ∩ Bd)) (e y) := by
  intro y hy
  obtain ⟨e, he, hye, hn⟩ := hnormal y ((relocate_doublePointSet D R).subset hy)
  let Q := R.domain ∩ (D ∘ R.toOld) ⁻¹' e.source
  let P := D.domain ∩ (⇑D) ⁻¹' e.source
  have hb : BijOn R.toOld Q P := by
    refine ⟨fun x hx => ⟨R.map.bijOn.mapsTo hx.1, hx.2⟩,
      R.map.bijOn.injOn.mono inter_subset_left, ?_⟩
    intro z hz
    obtain ⟨x, hx, hxz⟩ := R.map.bijOn.surjOn hz.1
    refine ⟨x, ⟨hx, ?_⟩, hxz⟩
    change D (R.toOld x) ∈ e.source
    rw [hxz]
    exact hz.2
  have ht : ∀ x ∈ R.domain, R.toOld x ∈ P → x ∈ Q :=
    fun x hx hxp => ⟨hx, hxp.2⟩
  exact ⟨e, he, hye,
    hn.precomp_bijOn_of_isPLHomeomorphOn R.map hb inter_subset_left inter_subset_left ht⟩

end ActualMap

end RauzyN4.ReturningAnnulusOuterModel
