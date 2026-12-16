import RauzyN4.ActualAnnularSourceSheets
import RauzyN4.AnnularEssentialCircleDescent
import RauzyN4.AnnularDoubleModel

/-!
The complete essential closed-branch case for the actual annular
descent state.  Its source circles and their PL branch maps are read
from the actual source-sheet package.  The absence of a disk-bounding
sheet proves both circles essential.  The existing actual surgery then
constructs the next map and all common descent invariants are derived
on the same original source and in the same original copy.
-/

noncomputable section
open Set Topology Classical
open scoped Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularEssentialCaseInvariants

open AnnularNormalization

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ Icc (0 : ℝ) 1

theorem exists_step_in_actual_double
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) :
    letI := combinatorialChartedSpace (double 3 N)
      (isCombinatorialManifold_double_succ_succ N hN)
    ∀ (D : FiniteSurfaceMap (double 3 N).space) (κ : (Fin 3 → ℝ) × ℝ → Plane),
      IsPLHomeomorphOn κ Cylinder D.domain →
      MapsTo (⇑D) D.domain (AnnularDoubleModel.copyCarrier N) →
      D.domain ∩ (⇑D) ⁻¹' AnnularDoubleModel.boundaryWall N = frontier D.domain →
      (∀ z ∈ Circle, D.domain ∩ (⇑D) ⁻¹' {D (κ (z, 1))} = {κ (z, 1)}) →
      (∀ x ∈ D.domain, ∃ U ∈ 𝓝[D.domain] x, InjOn (⇑D) U) →
      (∀ y, (D.domain ∩ (⇑D) ⁻¹' {y}).encard ≤ 2) →
      (∀ y ∈ doublePointSet (⇑D) D.domain,
        ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) (double 3 N).space, y ∈ e.source ∧
          HasPLNormalDoubleCrossingAt (e ∘ ⇑D) (D.domain ∩ (⇑D) ⁻¹' e.source)
            (e '' (e.source ∩ AnnularDoubleModel.boundaryWall N)) (e y)) →
      ∀ B : Set (double 3 N).space,
      (∀ y ∈ range D.boundary, B ∈ 𝓝[AnnularDoubleModel.boundaryWall N] y) →
      ∀ (T : AnnularFiniteBranches.Data
        (Subtype.val '' doublePointSet (⇑D) D.domain)
        (Subtype.val '' AnnularDoubleModel.boundaryWall N))
        (A : AnnularSourceSheets.Data D.domain (Subtype.val ∘ ⇑D) T.carrier
          (fun c => Disjoint (T.carrier c) (Subtype.val '' AnnularDoubleModel.boundaryWall N))),
      (¬ ∃ c, Disjoint (T.carrier c) (Subtype.val '' AnnularDoubleModel.boundaryWall N) ∧
        ∃ b Q, IsPLBall 2 Q ∧ Q ⊆ D.domain ∧ frontier Q = A.sheet c b) →
      ∀ c : T.Branch, Disjoint (T.carrier c) (Subtype.val '' AnnularDoubleModel.boundaryWall N) →
      ∃ (G : FiniteSurfaceMap (double 3 N).space) (I : Finset T.Branch),
        G.domain = D.domain ∧ IsPLHomeomorphOn κ Cylinder G.domain ∧
        (∀ z ∈ Circle, G (κ (z, 1)) = D (κ (z, 1))) ∧
        (∀ z ∈ Circle, G.domain ∩ (⇑G) ⁻¹' {G (κ (z, 1))} = {κ (z, 1)}) ∧
        MapsTo (⇑G) G.domain (AnnularDoubleModel.copyCarrier N) ∧
        G.domain ∩ (⇑G) ⁻¹' AnnularDoubleModel.boundaryWall N = frontier G.domain ∧
        (∀ y ∈ range G.boundary, B ∈ 𝓝[AnnularDoubleModel.boundaryWall N] y) ∧
        (∀ x ∈ frontier G.domain, G x ∈ B) ∧
        (∀ x ∈ G.domain, ∃ U ∈ 𝓝[G.domain] x, InjOn (⇑G) U) ∧
        (∀ y, (G.domain ∩ (⇑G) ⁻¹' {y}).encard ≤ 2) ∧
        (∀ y ∈ doublePointSet (⇑G) G.domain,
          ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) (double 3 N).space, y ∈ e.source ∧
            HasPLNormalDoubleCrossingAt (e ∘ ⇑G) (G.domain ∩ (⇑G) ⁻¹' e.source)
              (e '' (e.source ∩ AnnularDoubleModel.boundaryWall N)) (e y)) ∧
        c ∉ I ∧ I.card < Fintype.card T.Branch ∧
        doublePointSet (⇑G) G.domain = ⋃ i ∈ I, T.inCarrier (double 3 N).space i ∧
        (⇑G) '' G.domain ⊆ (⇑D) '' D.domain ∧ range G.boundary = range D.boundary ∧
        (⇑G) '' (κ '' (Circle ×ˢ ({0} : Set ℝ))) =
          (⇑D) '' (κ '' (Circle ×ˢ ({0} : Set ℝ))) := by
  let _ := combinatorialChartedSpace (double 3 N)
    (isCombinatorialManifold_double_succ_succ N hN)
  intro D κ hκ hDC hproper hclean hloc hcard hnormal B hbuffer T A hnoDisk c hc
  let R := boundaryRelSubdivision 3 N
  let Bd := boundaryComplex 3 N
  letI : Finite R.faces := (boundaryRelSubdivision_faces_finite 3 N).to_subtype
  letI : Finite (double 3 N).faces :=
    (gluedComplex_faces_finite R N (isGlueIso_id Bd)
      (boundaryComplex_faces_subset 3 N)
      (boundaryComplex_full_boundaryRelSubdivision 3 N)).to_subtype
  have hess (b : Bool) :
      ¬ ∃ (Q : Set Plane) (r : (Fin 3 → ℝ) → Plane),
        IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) Q ∧ Q ⊆ D.domain ∧
          r '' Circle = A.sheet c b := by
    rintro ⟨Q, r, hr, hQP, hrb⟩
    exact hnoDisk ⟨c, hc, b, Q, ⟨r, hr⟩, hQP, hr.image_stdSimplexBoundary.symm.trans hrb⟩
  have hC₀ := A.circle c hc false
  have hC₁ := A.circle c hc true
  obtain ⟨G, I, hGdom, hlate, hearly, himage, hGproper, hboundary,
    hcI, hstrict, hraw, hGloc, hGcard, hGnormal, hGclean⟩ :=
    exists_actual_essential_circle_descent (double 3 N)
      (isCombinatorialManifold_double_succ_succ N hN) D κ hκ
      (AnnularDoubleModel.boundaryWall N) hproper hloc hcard hnormal
      hC₀.1 hC₁.1 hC₀.2 hC₁.2 (hess false) (hess true) (A.same_disjoint c)
      T.carrier A.target_cover T.branch_connected T.branch_closed T.pairwise_disjoint
      c (A.map_pl c false) (A.map_pl c true)
  have hcleanPoint : ∀ z ∈ Circle, ∀ x ∈ D.domain,
      D x = D (κ (z, 1)) → x = κ (z, 1) := by
    intro z hz x hx hxy
    have hmem : x ∈ D.domain ∩ (⇑D) ⁻¹' {D (κ (z, 1))} := ⟨hx, hxy⟩
    rw [hclean z hz] at hmem
    exact hmem
  have hbufferG : ∀ y ∈ range G.boundary, B ∈ 𝓝[AnnularDoubleModel.boundaryWall N] y := by
    intro y hy
    rw [hboundary] at hy
    exact hbuffer y hy
  have hrawval : doublePointSet (Subtype.val ∘ ⇑G) G.domain =
      Subtype.val '' doublePointSet (⇑G) G.domain :=
    doublePointSet_comp_of_injOn (⇑G) Subtype.val G.domain Subtype.val_injective.injOn
  have hnew : doublePointSet (⇑G) G.domain =
      ⋃ i ∈ I, T.inCarrier (double 3 N).space i := by
    ext y
    constructor
    · intro hy
      have hyraw : (y : E × E × ℝ) ∈ doublePointSet (Subtype.val ∘ ⇑G) G.domain :=
        hrawval.symm.subset ⟨y, hy, rfl⟩
      rw [hraw] at hyraw
      obtain ⟨i, hi⟩ := mem_iUnion.mp hyraw
      obtain ⟨hiI, hiy⟩ := mem_iUnion.mp hi
      exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hiI, hiy⟩⟩
    · intro hy
      obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      obtain ⟨hiI, hiy⟩ := mem_iUnion.mp hi
      have hyraw : (y : E × E × ℝ) ∈ doublePointSet (Subtype.val ∘ ⇑G) G.domain :=
        hraw.symm.subset (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hiI, hiy⟩⟩)
      exact Subtype.val_injective.mem_set_image.mp (hrawval.subset hyraw)
  refine ⟨G, I, hGdom, hGdom.symm ▸ hκ, hlate, ?_, ?_, hGproper,
    hbufferG, ?_, hGloc, hGcard, hGnormal, hcI, hstrict, hnew, himage, hboundary, hearly⟩
  · intro z hz
    ext x
    constructor
    · rintro ⟨hx, hxy⟩
      exact hGclean hcleanPoint z hz x hx hxy
    · intro hx
      have hxeq : x = κ (z, (1 : ℝ)) := hx
      subst x
      exact ⟨hGdom.symm ▸ hκ.bijOn.mapsTo ⟨hz, zero_le_one, le_rfl⟩, rfl⟩
  · intro x hx
    obtain ⟨y, hy, hyx⟩ := himage ⟨x, hx, rfl⟩
    exact hyx ▸ hDC hy
  · intro x hx
    exact mem_of_mem_nhdsWithin (hGproper.superset hx).2
      (hbufferG (G x) ⟨⟨x, hx⟩, rfl⟩)

end RauzyN4.AnnularEssentialCaseInvariants
