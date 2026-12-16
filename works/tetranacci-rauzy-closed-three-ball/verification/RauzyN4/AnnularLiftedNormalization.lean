import RauzyN4.AnnularGlobalNormalization
import RauzyN4.AnnularDoubleModel
import RauzyN4.AnnularLiftControl

/-!
Normalize the projection of an actual embedded surface in an actual
covering space.  The original finite three-manifold is first identified
with its distinguished copy in its double.  The normalizer chooses one
source injectivity scale before any error tolerance.  Compact covering
lift control then supplies the tolerance that keeps the endpoint lift
embedded.  All boundary tracks stay on the original marked boundary
wall and all protected late tracks are fixed pointwise.
-/

noncomputable section
open Set Topology Classical
open scoped Manifold ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularNormalization

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

theorem exists_relative_normalization_with_actual_embedded_lift
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) :
    letI := combinatorialChartedSpace (double 3 N)
      (isCombinatorialManifold_double_succ_succ N hN)
    ∀ (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))) [Finite K.faces],
      IsCombinatorialManifoldWithBoundary 2 K →
      ∀ (G : FiniteSurfaceMap (double 3 N).space), G.domain = K.space →
      ∀ (q : Y → N.space), IsCoveringMap q →
      ∀ (f : C(G.domain, Y)), Function.Injective f →
      (∀ x : G.domain,
        (G x : E × E × ℝ) = AnnularDoubleModel.inclusion N (q (f x))) →
      ∀ (B : Set (double 3 N).space),
      (∀ x ∈ G.domain, ∃ U ∈ 𝓝[G.domain] x, InjOn (⇑G) U) →
      (∀ y, (G.domain ∩ (⇑G) ⁻¹' {y}).encard ≤ 2) →
      (∀ z ∈ Set.range G.boundary, B ∈ 𝓝[AnnularDoubleModel.boundaryWall N] z) →
      MapsTo (⇑G) G.domain (AnnularDoubleModel.copyCarrier N) →
      G.domain ∩ (⇑G) ⁻¹' AnnularDoubleModel.boundaryWall N = frontier G.domain →
      ∀ {Z : Set (EuclideanSpace ℝ (Fin 2))}, IsCompact Z → Z ⊆ G.domain →
      (∀ x ∈ Z, ∀ y ∈ G.domain, G x = G y → x = y) →
      ∀ {ε : ℝ}, 0 < ε →
      ∃ (A : FiniteSurfaceMap (double 3 N).space)
        (H : C(I × G.domain, (double 3 N).space)) (L : C(I × G.domain, Y)),
        A.domain = G.domain ∧
        MapsTo (⇑A) A.domain (AnnularDoubleModel.copyCarrier N) ∧
        (∀ x ∈ A.domain, ∃ U ∈ 𝓝[A.domain] x, InjOn (⇑A) U) ∧
        (∀ y, (A.domain ∩ (⇑A) ⁻¹' {y}).encard ≤ 2) ∧
        A.domain ∩ (⇑A) ⁻¹' AnnularDoubleModel.boundaryWall N = frontier A.domain ∧
        (∀ z ∈ Set.range A.boundary, B ∈ 𝓝[AnnularDoubleModel.boundaryWall N] z) ∧
        EqOn (⇑A) (⇑G) Z ∧
        (∀ y ∈ (⇑G) '' Z, (⇑A) ⁻¹' {y} = (⇑G) ⁻¹' {y}) ∧
        (∀ x ∈ G.domain, dist (A x) (G x) < ε) ∧
        (∀ y ∈ doublePointSet (⇑A) A.domain,
          ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) (double 3 N).space, y ∈ e.source ∧
            HasPLNormalDoubleCrossingAt (⇑e ∘ ⇑A) (A.domain ∩ (⇑A) ⁻¹' e.source)
              (⇑e '' (e.source ∩ AnnularDoubleModel.boundaryWall N)) (e y)) ∧
        (∀ x : G.domain, H (0, x) = G x) ∧ (∀ x : G.domain, H (1, x) = A x) ∧
        (∀ r, H r ∈ AnnularDoubleModel.copyCarrier N) ∧
        (∀ r, H r ∈ AnnularDoubleModel.boundaryWall N ↔
          (r.2 : EuclideanSpace ℝ (Fin 2)) ∈ frontier G.domain) ∧
        (∀ r, (r.2 : EuclideanSpace ℝ (Fin 2)) ∈ frontier G.domain →
          B ∈ 𝓝[AnnularDoubleModel.boundaryWall N] (H r)) ∧
        (∀ r, (r.2 : EuclideanSpace ℝ (Fin 2)) ∈ Z → H r = G r.2) ∧
        (∀ r, dist (H r) (G r.2) < ε) ∧
        (∀ r, AnnularDoubleModel.inclusion N (q (L r)) = (H r : E × E × ℝ)) ∧
        (∀ x : G.domain, L (0, x) = f x) ∧
        Function.Injective (fun x : G.domain => L (1, x)) ∧
        ∀ t (x : G.domain),
          (x : EuclideanSpace ℝ (Fin 2)) ∈ Z → L (t, x) = f x := by
  let _ := combinatorialChartedSpace (double 3 N)
    (isCombinatorialManifold_double_succ_succ N hN)
  intro K _ hK G hGdomain q hq f hfinj hprojection B hloc hfiber hbuffer hmap hproper
    Z hZ hZG hclean ε hε
  letI : CompactSpace G.domain :=
    isCompact_iff_compactSpace.mp G.domainData.isPolyhedron.isCompact
  obtain ⟨e, heval, hewall⟩ := AnnularDoubleModel.exists_copy_homeomorph N
  let p : Y → AnnularDoubleModel.copyCarrier N := e ∘ q
  have hp : IsCoveringMap p := hq.homeomorph_comp e
  have hproj (x : G.domain) : (p (f x)).val = G x := by
    apply Subtype.ext
    exact (heval (q (f x))).trans (hprojection x).symm
  obtain ⟨κ, hκ, hnormalize⟩ :=
    exists_uniform_relative_normalizations_in_actual_double N hN K hK G hGdomain B
      hloc hfiber hbuffer hmap hproper hZ hZG hclean
  obtain ⟨δ, hδ, hlift⟩ :=
    AnnularLiftControl.exists_uniform_error_for_embedded_homotopy_lift hp f hfinj hκ
  have herror : 0 < min δ ε := lt_min hδ hε
  obtain ⟨A, hdom, hAC, hAloc, hAfib, hApr, hAbuf, hfixed, hFibers,
    hclose, hnormal, hscale, H, hH0, hH1, hHC, hHpr, hHB, hHZ, hHclose⟩ := hnormalize herror
  let HC : C(I × G.domain, AnnularDoubleModel.copyCarrier N) :=
    ⟨fun r => ⟨H r, hHC r⟩, H.continuous.subtype_mk _⟩
  have hzero : ∀ x : G.domain, HC (0, x) = p (f x) := by
    intro x
    apply Subtype.ext
    exact (hH0 x).trans (hproj x).symm
  have hCclose : ∀ r, dist (HC r) (p (f r.2)) < δ := by
    intro r
    change dist (H r) (p (f r.2)).val < δ
    rw [hproj]
    exact (hHclose r).trans_le (min_le_left _ _)
  have hCscale : UniformInjectivityScale (univ : Set G.domain)
      (fun x => HC (1, x)) κ := by
    intro x hx z hz hdist heq
    apply Subtype.ext
    apply hscale x x.property z z.property hdist
    have h : H (1, x) = H (1, z) := congrArg Subtype.val heq
    rwa [hH1 x, hH1 z] at h
  obtain ⟨L, hLproj, hL0, hLinj, hLfixed⟩ := hlift HC hzero hCclose hCscale
  refine ⟨A, H, L, hdom, hAC, hAloc, hAfib, hApr, hAbuf, hfixed, hFibers,
    fun x hx => (hclose x hx).trans_le (min_le_right _ _), hnormal,
    hH0, hH1, hHC, hHpr, hHB, hHZ,
    fun r => (hHclose r).trans_le (min_le_right _ _), ?_, hL0, hLinj, ?_⟩
  · intro r
    have h : (p (L r)).val = H r := congrArg Subtype.val (hLproj r)
    exact (heval (q (L r))).symm.trans (congrArg Subtype.val h)
  · intro t x hxZ
    apply hLfixed x _ t
    intro s
    apply Subtype.ext
    exact (hHZ (s, x) hxZ).trans (hproj x).symm

end RauzyN4.AnnularNormalization
