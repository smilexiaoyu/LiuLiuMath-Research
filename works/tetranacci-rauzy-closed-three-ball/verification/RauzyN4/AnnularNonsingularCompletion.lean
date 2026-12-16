import RauzyN4.AnnularDoubleReturn
import RauzyN4.AnnularBranchRecount
import RauzyN4.PlanarAnnulusSource

/-!
The zero-complexity endpoint is returned to the original manifold.
The empty actual double locus proves injectivity; the inverse of the
literal inclusion into the double then supplies an actual PL embedded
annulus, with the prescribed late parameterization and original marked
boundary buffer.  No desired embedded annulus is an input.
-/

noncomputable section
open Set Topology Classical
open scoped Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularDoubleModel

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ Icc (0 : ℝ) 1
private abbrev Ends : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ ({0, 1} : Set ℝ)

private theorem boundaryComplex_eq_canonical
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : DecidableEq F) (n : ℕ) (K : Geometry.SimplicialComplex ℝ F) :
    @boundaryComplex F _ _ d n K = @boundaryComplex F _ _ (Classical.decEq F) n K := by
  exact congrArg (fun d' : DecidableEq F => @boundaryComplex F _ _ d' n K)
    (Subsingleton.elim d (Classical.decEq F))

private theorem ends_subset_cylinder : Ends ⊆ Cylinder := by
  rintro p ⟨hz, h0 | h1⟩
  · exact ⟨hz, h0.symm ▸ ⟨le_rfl, zero_le_one⟩⟩
  · exact ⟨hz, h1.symm ▸ ⟨zero_le_one, le_rfl⟩⟩

theorem injOn_of_empty_double_locus {X Y : Type*} {P : Set X} {f : X → Y}
    (hD : doublePointSet f P = ∅) : InjOn f P := by
  intro x hx y hy hxy
  by_contra hne
  have h : f x ∈ doublePointSet f P := ⟨x, hx, y, hy, hne, rfl, hxy.symm⟩
  rw [hD] at h
  exact h

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Actual zero branch count is the literal empty double locus, hence
injectivity of the actual finite-surface map. -/
theorem empty_double_locus_of_actual_branch_count_zero
    {M : Set E} [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (D : RauzyN4.AnnularNormalization.FiniteSurfaceMap M) (Bd : Set M)
    (T : RauzyN4.AnnularFiniteBranches.Data
      (Subtype.val '' doublePointSet (⇑D) D.domain) (Subtype.val '' Bd))
    (hzero : Nat.card T.Branch = 0) : doublePointSet (⇑D) D.domain = ∅ := by
  have hS := T.space_eq_empty_of_branch_card_zero hzero
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  have h : (y : E) ∈ Subtype.val '' doublePointSet (⇑D) D.domain := ⟨y, hy, rfl⟩
  rw [hS] at h
  exact h

/-- The actual nonsingular stage produces the requested PL annulus in
the original carrier.  Its entire intrinsic boundary stays in the
specified original boundary buffer, and its late marking is literal. -/
theorem exists_actual_embedded_annulus_of_empty_double_locus
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) :
    letI := combinatorialChartedSpace (double 3 N)
      (isCombinatorialManifold_double_succ_succ N hN)
    ∀ (D : RauzyN4.AnnularNormalization.FiniteSurfaceMap (double 3 N).space)
      (φ : (Fin 3 → ℝ) × ℝ → Plane),
      IsPLHomeomorphOn φ Cylinder D.domain →
      MapsTo (⇑D) D.domain (copyCarrier N) →
      D.domain ∩ (⇑D) ⁻¹' boundaryWall N = frontier D.domain →
      doublePointSet (⇑D) D.domain = ∅ →
      ∀ (γ : (Fin 3 → ℝ) → E), MapsTo γ Circle N.space →
      (∀ z ∈ Circle, (D (φ (z, 1)) : E × E × ℝ) = inclusion N (γ z)) →
      ∀ (V : Set E),
      (∀ z ∈ range D.boundary, markedBoundary N V ∈ 𝓝[boundaryWall N] z) →
      ∃ k : (Fin 3 → ℝ) × ℝ → E,
        IsPLHomeomorphOn k Cylinder (k '' Cylinder) ∧ MapsTo k Cylinder N.space ∧
        (∀ z ∈ Circle, k (z, 1) = γ z) ∧
        (∀ p ∈ Cylinder, k p ∈ (boundaryComplex 3 N).space ↔ p.2 = 0 ∨ p.2 = 1) ∧
        MapsTo k Ends ((boundaryComplex 3 N).space ∩ V) ∧
        (∀ p ∈ Cylinder, inclusion N (k p) = (D (φ p) : E × E × ℝ)) := by
  let _ := combinatorialChartedSpace (double 3 N)
    (isCombinatorialManifold_double_succ_succ N hN)
  intro D φ hφ hDC hproper hDempty γ hγN hlate V hbuffer
  obtain ⟨v, hvPL, hvN, hvval, hvwall, hvsame, hvmarked⟩ :=
    exists_piecewiseAffine_return N hN D hDC
  have hDinj := injOn_of_empty_double_locus hDempty
  have hvinj : InjOn v D.domain := by
    intro x hx y hy hxy
    exact hDinj hx hy ((hvsame x hx y hy).mp hxy)
  have hC : IsPLSphere 1 Circle := by
    change IsPLSphere 1 (stdSimplexBoundary 2)
    rw [← simplexBoundary_stdVertices_space 1]
    exact isPLSphere_simplexBoundary_std 1
  have hCylinder : IsPolyhedron Cylinder := hC.isPolyhedron.prod isHPolytope_Icc.isPolyhedron
  let k : (Fin 3 → ℝ) × ℝ → E := v ∘ φ
  have hkPL : IsPiecewiseAffineOn k Cylinder :=
    (hvPL.comp hφ.isPiecewiseAffineOn).mono_of_isPolyhedron hCylinder
      (fun p hp => ⟨hp, hφ.bijOn.mapsTo hp⟩)
  have hkinj : InjOn k Cylinder := hvinj.comp hφ.bijOn.injOn hφ.bijOn.mapsTo
  have hkN : MapsTo k Cylinder N.space := hvN.comp hφ.bijOn.mapsTo
  obtain ⟨K, hKfin, hKspace⟩ := D.domainData.isPolyhedron.exists_simplicialComplex
  letI : Finite K.faces := hKfin.to_subtype
  have hφK : IsPLHomeomorphOn φ Cylinder K.space := hKspace.symm ▸ hφ
  obtain ⟨hK, hKbd⟩ := PlanarAnnulusSource.finite_manifold_and_boundary_of_standard_annulus K hφK
  have hfront : frontier D.domain = φ '' Ends := by
    have hfr := frontier_space_eq_boundaryComplex_space_of_finrank (by simp) K hK
    simp only [boundaryComplex_eq_canonical] at hfr hKbd
    have h := hfr.trans hKbd
    rwa [hKspace] at h
  have hend (p : (Fin 3 → ℝ) × ℝ) (hp : p ∈ Cylinder) :
      φ p ∈ frontier D.domain ↔ p.2 = 0 ∨ p.2 = 1 := by
    rw [hfront]
    constructor
    · rintro ⟨r, hr, heq⟩
      have hrp : r = p := hφ.bijOn.injOn (ends_subset_cylinder hr) hp heq
      exact hrp ▸ hr.2
    · intro hpend
      exact ⟨p, ⟨hp.1, hpend⟩, rfl⟩
  have hwallproper (x : Plane) (hx : x ∈ D.domain) :
      D x ∈ boundaryWall N ↔ x ∈ frontier D.domain :=
    ⟨fun hb => hproper.subset ⟨hx, hb⟩, fun hfr => (hproper.superset hfr).2⟩
  have hkproper (p : (Fin 3 → ℝ) × ℝ) (hp : p ∈ Cylinder) :
      k p ∈ (boundaryComplex 3 N).space ↔ p.2 = 0 ∨ p.2 = 1 :=
    (hvwall (φ p) (hφ.bijOn.mapsTo hp)).trans
      ((hwallproper (φ p) (hφ.bijOn.mapsTo hp)).trans (hend p hp))
  refine ⟨k, isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hCylinder hkPL
    hkinj.bijOn_image, hkN, ?_, hkproper, ?_, ?_⟩
  · intro z hz
    apply (inclusion_isPLHomeomorphOn N).bijOn.injOn
      (hkN ⟨hz, zero_le_one, le_rfl⟩) (hγN hz)
    exact (hvval (φ (z, 1)) (hφ.bijOn.mapsTo ⟨hz, zero_le_one, le_rfl⟩)).trans (hlate z hz)
  · intro p hp
    have hpC := ends_subset_cylinder hp
    have hxD := hφ.bijOn.mapsTo hpC
    have hxfr : φ p ∈ frontier D.domain := (hend p hpC).mpr hp.2
    have hxwall := (hwallproper (φ p) hxD).mpr hxfr
    exact ⟨(hkproper p hpC).mpr hp.2,
      hvmarked (φ p) hxD V (mem_of_mem_nhdsWithin hxwall
        (hbuffer (D (φ p)) ⟨⟨φ p, hxfr⟩, rfl⟩))⟩
  · intro p hp
    exact hvval (φ p) (hφ.bijOn.mapsTo hp)

/-- Direct endpoint of induction on the actual rebuilt branch count. -/
theorem exists_actual_embedded_annulus_of_actual_branch_count_zero
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) :
    letI := combinatorialChartedSpace (double 3 N)
      (isCombinatorialManifold_double_succ_succ N hN)
    ∀ (D : RauzyN4.AnnularNormalization.FiniteSurfaceMap (double 3 N).space)
      (φ : (Fin 3 → ℝ) × ℝ → Plane),
      IsPLHomeomorphOn φ Cylinder D.domain →
      MapsTo (⇑D) D.domain (copyCarrier N) →
      D.domain ∩ (⇑D) ⁻¹' boundaryWall N = frontier D.domain →
      ∀ T : RauzyN4.AnnularFiniteBranches.Data
        (Subtype.val '' doublePointSet (⇑D) D.domain) (Subtype.val '' boundaryWall N),
      Nat.card T.Branch = 0 →
      ∀ (γ : (Fin 3 → ℝ) → E), MapsTo γ Circle N.space →
      (∀ z ∈ Circle, (D (φ (z, 1)) : E × E × ℝ) = inclusion N (γ z)) →
      ∀ (V : Set E),
      (∀ z ∈ range D.boundary, markedBoundary N V ∈ 𝓝[boundaryWall N] z) →
      ∃ k : (Fin 3 → ℝ) × ℝ → E,
        IsPLHomeomorphOn k Cylinder (k '' Cylinder) ∧ MapsTo k Cylinder N.space ∧
        (∀ z ∈ Circle, k (z, 1) = γ z) ∧
        (∀ p ∈ Cylinder, k p ∈ (boundaryComplex 3 N).space ↔ p.2 = 0 ∨ p.2 = 1) ∧
        MapsTo k Ends ((boundaryComplex 3 N).space ∩ V) ∧
        (∀ p ∈ Cylinder, inclusion N (k p) = (D (φ p) : E × E × ℝ)) := by
  let _ := combinatorialChartedSpace (double 3 N)
    (isCombinatorialManifold_double_succ_succ N hN)
  intro D φ hφ hDC hproper T hzero γ hγN hlate V hbuffer
  exact exists_actual_embedded_annulus_of_empty_double_locus N hN D φ hφ hDC hproper
    (empty_double_locus_of_actual_branch_count_zero D (boundaryWall N) T hzero)
    γ hγN hlate V hbuffer

end RauzyN4.AnnularDoubleModel
