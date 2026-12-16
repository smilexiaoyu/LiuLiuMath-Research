import RauzyN4.AnnularLiftedNormalization
import RauzyN4.AnnularDoubleReturn
import RauzyN4.AnnularPLLiftRegularity
import RauzyN4.AnnularPlaneTransport
import RauzyN4.PlanarAnnulusSource
import Mathlib.Topology.Connected.Clopen

/-!
The actual front half of one adjacent two-cover descent.  The input is
an actual embedded PL annulus in the actual finite covering carrier.
The entire Euclidean source, the projected finite-surface map, the
distinguished copy in the double, and the normalizing homotopy are
constructed internally.  Its endpoint has an actual embedded PL lift.
The original late parameterization is retained pointwise and every new
boundary value remains in the prescribed original boundary buffer.
-/

noncomputable section
open Set Topology Classical
open scoped Manifold ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularNormalization

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ Icc (0 : ℝ) 1
private abbrev Ends : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ ({0, 1} : Set ℝ)
private abbrev Late : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ ({1} : Set ℝ)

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

private theorem late_subset_cylinder : Late ⊆ Cylinder := by
  rintro p ⟨hz, h1⟩
  exact ⟨hz, h1.symm ▸ ⟨zero_le_one, le_rfl⟩⟩

/-- The whole standard annulus has an internally constructed finite
Euclidean-plane source, with its actual two boundary circles. -/
theorem exists_actual_euclidean_annular_source :
    ∃ (K : Geometry.SimplicialComplex ℝ Plane) (_ : Finite K.faces)
      (φ : (Fin 3 → ℝ) × ℝ → Plane),
      IsCombinatorialManifoldWithBoundary 2 K ∧ K.space.Nonempty ∧
      IsPLHomeomorphOn φ Cylinder K.space ∧
      (boundaryComplex 2 K).space = φ '' Ends := by
  obtain ⟨P, φ, hP, hφ⟩ := PlanarAnnulusSource.exists_planar_pl_model
  let e := AnnularPlaneTransport.euclideanToPlane.symm
  have he : IsPLHomeomorphOn e P (e '' P) :=
    AnnularPlaneTransport.linear_image_pl e hP
  have heP : IsPolyhedron (e '' P) :=
    hP.image_of_isPiecewiseAffineOn he.isPiecewiseAffineOn e.injective.injOn
  obtain ⟨K, hKfin, hKspace⟩ := heP.exists_simplicialComplex
  letI : Finite K.faces := hKfin.to_subtype
  have hψ : IsPLHomeomorphOn (e ∘ φ) Cylinder K.space :=
    hKspace.symm ▸ hφ.trans he
  obtain ⟨hK, hKbd⟩ :=
    PlanarAnnulusSource.finite_manifold_and_boundary_of_standard_annulus K hψ
  have hC : IsPLSphere 1 Circle := by
    change IsPLSphere 1 (stdSimplexBoundary 2)
    rw [← simplexBoundary_stdVertices_space 1]
    exact isPLSphere_simplexBoundary_std 1
  obtain ⟨z, hz⟩ := hC.isConnected.nonempty
  refine ⟨K, inferInstance, e ∘ φ, hK,
    ⟨(e ∘ φ) (z, 1), hψ.bijOn.mapsTo ⟨hz, zero_le_one, le_rfl⟩⟩,
    hψ, ?_⟩
  simpa only [boundaryComplex_eq_canonical] using hKbd

/-- A real finite covering and a real embedded finite surface produce
the normal projected map and its embedded PA lift.  No projected
finite-surface record, normalizer, copy map, or upstairs error bound is
an input.  The injectivity scale and lift tolerance are chosen inside
the relative normalizer before the perturbation is constructed. -/
theorem exists_relative_normalization_of_actual_finite_cover_embedding
    {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N)
    (Q : Geometry.SimplicialComplex ℝ F) [Finite Q.faces]
    (π : F → E) (hπ : IsPiecewiseAffineOn π Q.space)
    (q : Q.space → N.space) (hq : IsCoveringMap q)
    (hqval : ∀ x : Q.space, (q x : E) = π x)
    (hcard : ∀ y : N.space, (q ⁻¹' {y}).encard = 2) :
    letI := combinatorialChartedSpace (double 3 N)
      (isCombinatorialManifold_double_succ_succ N hN)
    ∀ (K : Geometry.SimplicialComplex ℝ Plane) [Finite K.faces],
      IsCombinatorialManifoldWithBoundary 2 K → K.space.Nonempty →
      ∀ (u : Plane → F), IsPiecewiseAffineOn u K.space →
      MapsTo u K.space Q.space → InjOn u K.space →
      K.space ∩ (π ∘ u) ⁻¹' (boundaryComplex 3 N).space = (boundaryComplex 2 K).space →
      ∀ (V : Set E),
      (∀ x ∈ (boundaryComplex 2 K).space, V ∈ 𝓝[(boundaryComplex 3 N).space] (π (u x))) →
      ∀ {Z : Set Plane}, IsCompact Z → Z ⊆ K.space →
      (∀ x ∈ Z, ∀ y ∈ K.space, π (u x) = π (u y) → x = y) →
      ∃ (A : FiniteSurfaceMap (double 3 N).space) (u' : Plane → F) (v : Plane → E),
        A.domain = K.space ∧
        IsPiecewiseAffineOn u' K.space ∧ MapsTo u' K.space Q.space ∧ InjOn u' K.space ∧
        IsPiecewiseAffineOn v K.space ∧ MapsTo v K.space N.space ∧ EqOn (π ∘ u') v K.space ∧
        (∀ x ∈ K.space, AnnularDoubleModel.inclusion N (v x) = (A x : E × E × ℝ)) ∧
        K.space ∩ v ⁻¹' (boundaryComplex 3 N).space = (boundaryComplex 2 K).space ∧
        MapsTo (⇑A) A.domain (AnnularDoubleModel.copyCarrier N) ∧
        (∀ x ∈ A.domain, ∃ U ∈ 𝓝[A.domain] x, InjOn (⇑A) U) ∧
        (∀ y, (A.domain ∩ (⇑A) ⁻¹' {y}).encard ≤ 2) ∧
        A.domain ∩ (⇑A) ⁻¹' AnnularDoubleModel.boundaryWall N = frontier A.domain ∧
        (∀ z ∈ range A.boundary, AnnularDoubleModel.markedBoundary N V ∈
          𝓝[AnnularDoubleModel.boundaryWall N] z) ∧
        EqOn u' u Z ∧
        (∀ x ∈ Z, ∀ y ∈ K.space, A x = A y → x = y) ∧
        (∀ x ∈ frontier K.space, v x ∈ V) ∧
        (∀ y ∈ doublePointSet (⇑A) A.domain,
          ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) (double 3 N).space, y ∈ e.source ∧
            HasPLNormalDoubleCrossingAt (⇑e ∘ ⇑A) (A.domain ∩ (⇑A) ⁻¹' e.source)
              (⇑e '' (e.source ∩ AnnularDoubleModel.boundaryWall N)) (e y)) ∧
        (∀ R : Set E,
          IsClopen (((↑) : ↥(AnnularDoubleModel.markedBoundary N V ∩
            AnnularDoubleModel.boundaryWall N) → (double 3 N).space) ⁻¹'
              AnnularDoubleModel.markedBoundary N R) →
          ∀ x ∈ frontier K.space, π (u x) ∈ R →
            A x ∈ AnnularDoubleModel.markedBoundary N R) := by
  let _ := combinatorialChartedSpace (double 3 N)
    (isCombinatorialManifold_double_succ_succ N hN)
  letI : CompactSpace Q.space := isCompact_iff_compactSpace.mp (isPolyhedron_space Q).isCompact
  intro K _ hK hKne u hu huQ huinj hproper V hV Z hZ hZK hclean
  have hprojPL : IsPiecewiseAffineOn (π ∘ u) K.space :=
    (hπ.comp hu).mono_of_isPolyhedron (isPolyhedron_space K) (fun x hx => ⟨hx, huQ hx⟩)
  have hprojN : MapsTo (π ∘ u) K.space N.space := by
    intro x hx
    have h := (q ⟨u x, huQ hx⟩).property
    rwa [hqval] at h
  obtain ⟨hloc, hfiber⟩ := Covering.locally_injective_fiber_le_of_isCoveringMap_restrict
    hq hqval hu.continuousOn huinj huQ (fun y => (hcard y).le)
  obtain ⟨D, hDdom, hDval, hDPL, hDC, hDproper, hDloc, hDfiber,
    hDsame, hDwall, hDdouble⟩ :=
    AnnularDoubleModel.exists_actual_finite_surface_map N hN K hK hKne
      (π ∘ u) hprojPL hprojN hloc hfiber hproper
  have hfront : frontier K.space = (boundaryComplex 2 K).space := by
    simpa only [boundaryComplex_eq_canonical] using
      frontier_space_eq_boundaryComplex_space_of_finrank (by simp) K hK
  have hcont : Continuous (fun x : D.domain => u x) := by
    apply continuousOn_iff_continuous_domRestrict.mp
    rw [hDdom]
    exact hu.continuousOn
  let f : C(D.domain, Q.space) :=
    ⟨fun x => ⟨u x, huQ (hDdom ▸ x.property)⟩, hcont.subtype_mk _⟩
  have hfinj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    exact huinj (hDdom ▸ x.property) (hDdom ▸ y.property) (congrArg Subtype.val hxy)
  have hprojection (x : D.domain) :
      (D x : E × E × ℝ) = AnnularDoubleModel.inclusion N (q (f x)) := by
    calc
      (D x : E × E × ℝ) = AnnularDoubleModel.inclusion N (π (u x)) :=
        hDval (hDdom ▸ x.property)
      _ = AnnularDoubleModel.inclusion N (q (f x)) :=
        (congrArg (AnnularDoubleModel.inclusion N) (hqval (f x))).symm
  have hbuffer : ∀ z ∈ range D.boundary,
      AnnularDoubleModel.markedBoundary N V ∈ 𝓝[AnnularDoubleModel.boundaryWall N] z := by
    rintro z ⟨x, rfl⟩
    have hxb : (x : Plane) ∈ (boundaryComplex 2 K).space := by
      rw [← hfront, ← hDdom]
      exact x.property
    have hxK := boundaryComplex_space_subset 2 K hxb
    have hfx : π (u x) ∈ (boundaryComplex 3 N).space := (hproper.symm ▸ hxb).2
    exact AnnularDoubleModel.markedBoundary_mem_nhdsWithin N hfx (hDval hxK) (hV x hxb)
  have hZD : Z ⊆ D.domain := hDdom.symm ▸ hZK
  have hcleanD : ∀ x ∈ Z, ∀ y ∈ D.domain, D x = D y → x = y := by
    intro x hx y hy hxy
    exact hclean x hx y (hDdom ▸ hy)
      ((hDsame x (hZK hx) y (hDdom ▸ hy)).mp hxy)
  obtain ⟨A, H, L, hAdom, hAC, hAloc, hAfiber, hAproper, hAbuffer,
    hfixed, hprotected, hclose, hnormal, hH0, hH1, hHC, hHproper,
    hHbuffer, hHZ, hHclose, hLprojection, hL0, hLinj, hLfixed⟩ :=
    exists_relative_normalization_with_actual_embedded_lift N hN K hK D hDdom
      q hq f hfinj hprojection (AnnularDoubleModel.markedBoundary N V)
      hDloc hDfiber hbuffer hDC hDproper hZ hZD hcleanD (show (0 : ℝ) < 1 from zero_lt_one)
  have hAK : A.domain = K.space := hAdom.trans hDdom
  obtain ⟨v, hvPL, hvN, hvval, hvwall, hvsame, hvmarked⟩ :=
    AnnularDoubleModel.exists_piecewiseAffine_return N hN A hAC
  let ell : C(D.domain, Q.space) :=
    ⟨fun x => L (1, x), L.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hellproj (x : D.domain) : π (ell x) = v x := by
    have hxA : (x : Plane) ∈ A.domain := hAdom.symm ▸ x.property
    apply (AnnularDoubleModel.inclusion_isPLHomeomorphOn N).bijOn.injOn
      (show π (ell x) ∈ N.space from (hqval (ell x)) ▸ (q (ell x)).property) (hvN hxA)
    calc
      AnnularDoubleModel.inclusion N (π (ell x)) =
          AnnularDoubleModel.inclusion N (q (L (1, x))) :=
        (congrArg (AnnularDoubleModel.inclusion N) (hqval (ell x))).symm
      _ = (H (1, x) : E × E × ℝ) := hLprojection (1, x)
      _ = (A x : E × E × ℝ) := congrArg Subtype.val (hH1 x)
      _ = AnnularDoubleModel.inclusion N (v x) := (hvval x hxA).symm
  obtain ⟨u', hu'PL, hu'Q, hu'proj, hu'val, hu'inj⟩ :=
    AnnularPLLiftRegularity.exists_piecewiseAffine_realization_of_cover_lift
      (isPolyhedron_space Q) π hπ q hq hqval (hAdom ▸ hvPL) ell hellproj
  have hvproper : K.space ∩ v ⁻¹' (boundaryComplex 3 N).space = (boundaryComplex 2 K).space := by
    rw [← hfront, ← hAK]
    have hset : A.domain ∩ v ⁻¹' (boundaryComplex 3 N).space =
        A.domain ∩ (⇑A) ⁻¹' AnnularDoubleModel.boundaryWall N := by
      ext x
      exact and_congr_right fun hx => hvwall x hx
    exact hset.trans hAproper
  refine ⟨A, u', v, hAK, hDdom ▸ hu'PL, hDdom ▸ hu'Q,
    hDdom ▸ hu'inj hLinj, hAK ▸ hvPL, hAK ▸ hvN, hDdom ▸ hu'proj,
    fun x hx => hvval x (hAK.symm ▸ hx), hvproper,
    hAC, hAloc, hAfiber, hAproper, hAbuffer, ?_, ?_, ?_, hnormal, ?_⟩
  · intro x hx
    let xD : D.domain := ⟨x, hZD hx⟩
    calc
      u' x = (ell xD : F) := hu'val xD
      _ = (L (1, xD) : F) := rfl
      _ = (f xD : F) := congrArg Subtype.val (hLfixed 1 xD hx)
      _ = u x := rfl
  · intro x hx y hy hxy
    have hyA : y ∈ (⇑A) ⁻¹' {D x} := hxy.symm.trans (hfixed hx)
    rw [hprotected (D x) ⟨x, hx, rfl⟩] at hyA
    exact hcleanD x hx y (hDdom.symm ▸ hy) hyA.symm
  · intro x hx
    have hxfr : x ∈ frontier A.domain := hAK.symm ▸ hx
    have hxA := A.frontier_subset_domain hxfr
    have hxwall : A x ∈ AnnularDoubleModel.boundaryWall N := (hAproper.symm ▸ hxfr).2
    exact hvmarked x hxA V (mem_of_mem_nhdsWithin hxwall
      (hAbuffer (A x) ⟨⟨x, hxfr⟩, rfl⟩))
  · intro R hR x hx hxR
    have hxK : x ∈ K.space := boundaryComplex_space_subset 2 K (hfront.subset hx)
    have hxD : x ∈ frontier D.domain := hDdom.symm ▸ hx
    let xD : D.domain := ⟨x, hDdom.symm ▸ hxK⟩
    let track : I → ↥(AnnularDoubleModel.markedBoundary N V ∩
        AnnularDoubleModel.boundaryWall N) := fun t =>
      ⟨H (t, xD),
        mem_of_mem_nhdsWithin ((hHproper (t, xD)).mpr hxD) (hHbuffer (t, xD) hxD),
        (hHproper (t, xD)).mpr hxD⟩
    have htrack : Continuous track :=
      (H.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
    have hzero : track 0 ∈ (((↑) : ↥(AnnularDoubleModel.markedBoundary N V ∩
        AnnularDoubleModel.boundaryWall N) → (double 3 N).space) ⁻¹'
          AnnularDoubleModel.markedBoundary N R) := by
      change H (0, xD) ∈ AnnularDoubleModel.markedBoundary N R
      rw [hH0 xD]
      change (D x : E × E × ℝ) ∈ AnnularDoubleModel.inclusion N ''
        ((boundaryComplex 3 N).space ∩ R)
      exact ⟨π (u x), ⟨(hproper.superset (hfront.subset hx)).2, hxR⟩, (hDval hxK).symm⟩
    have hwhole := isPreconnected_univ.subset_isClopen (hR.preimage htrack)
      (show (univ ∩ track ⁻¹' (((↑) : ↥(AnnularDoubleModel.markedBoundary N V ∩
        AnnularDoubleModel.boundaryWall N) → (double 3 N).space) ⁻¹'
          AnnularDoubleModel.markedBoundary N R)).Nonempty from
        ⟨0, mem_univ _, hzero⟩)
    have hone := hwhole (show (1 : I) ∈ univ from mem_univ _)
    change H (1, xD) ∈ AnnularDoubleModel.markedBoundary N R at hone
    rwa [hH1 xD] at hone

/-- The actual adjacent-cover entry point.  Its only geometric input
is the given embedded annulus and its actual two-cover projection.
In particular the finite Euclidean source and the initial projected
finite-surface map are outputs of internal constructions. -/
theorem exists_actual_adjacent_cover_annular_normalization
    {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N)
    (Q : Geometry.SimplicialComplex ℝ F) [Finite Q.faces]
    (π : F → E) (hπ : IsPiecewiseAffineOn π Q.space)
    (q : Q.space → N.space) (hq : IsCoveringMap q)
    (hqval : ∀ x : Q.space, (q x : E) = π x)
    (hcard : ∀ y : N.space, (q ⁻¹' {y}).encard = 2)
    (a : (Fin 3 → ℝ) × ℝ → F) (ha : IsPiecewiseAffineOn a Cylinder)
    (haQ : MapsTo a Cylinder Q.space) (hainj : InjOn a Cylinder)
    (hproper : ∀ p ∈ Cylinder,
      π (a p) ∈ (boundaryComplex 3 N).space ↔ p.2 = 0 ∨ p.2 = 1)
    (hlate : ∀ z ∈ Circle, ∀ p ∈ Cylinder, π (a p) = π (a (z, 1)) → p = (z, 1))
    (V : Set E)
    (hV : ∀ p ∈ Ends, V ∈ 𝓝[(boundaryComplex 3 N).space] (π (a p))) :
    letI := combinatorialChartedSpace (double 3 N)
      (isCombinatorialManifold_double_succ_succ N hN)
    ∃ (K : Geometry.SimplicialComplex ℝ Plane) (_ : Finite K.faces)
      (φ : (Fin 3 → ℝ) × ℝ → Plane)
      (A : FiniteSurfaceMap (double 3 N).space) (u' : Plane → F) (v : Plane → E),
      IsCombinatorialManifoldWithBoundary 2 K ∧
      IsPLHomeomorphOn φ Cylinder K.space ∧
      (boundaryComplex 2 K).space = φ '' Ends ∧ A.domain = K.space ∧
      IsPiecewiseAffineOn u' K.space ∧ MapsTo u' K.space Q.space ∧ InjOn u' K.space ∧
      IsPiecewiseAffineOn v K.space ∧ MapsTo v K.space N.space ∧ EqOn (π ∘ u') v K.space ∧
      (∀ x ∈ K.space, AnnularDoubleModel.inclusion N (v x) = (A x : E × E × ℝ)) ∧
      K.space ∩ v ⁻¹' (boundaryComplex 3 N).space = (boundaryComplex 2 K).space ∧
      MapsTo (⇑A) A.domain (AnnularDoubleModel.copyCarrier N) ∧
      (∀ x ∈ A.domain, ∃ U ∈ 𝓝[A.domain] x, InjOn (⇑A) U) ∧
      (∀ y, (A.domain ∩ (⇑A) ⁻¹' {y}).encard ≤ 2) ∧
      A.domain ∩ (⇑A) ⁻¹' AnnularDoubleModel.boundaryWall N = frontier A.domain ∧
      (∀ z ∈ range A.boundary, AnnularDoubleModel.markedBoundary N V ∈
        𝓝[AnnularDoubleModel.boundaryWall N] z) ∧
      (∀ x ∈ frontier K.space, v x ∈ V) ∧
      (∀ z ∈ Circle, u' (φ (z, 1)) = a (z, 1)) ∧
      (∀ z ∈ Circle, (A (φ (z, 1)) : E × E × ℝ) =
        AnnularDoubleModel.inclusion N (π (a (z, 1)))) ∧
      (∀ z ∈ Circle, ∀ x ∈ K.space, A x = A (φ (z, 1)) → x = φ (z, 1)) ∧
      (∀ y ∈ doublePointSet (⇑A) A.domain,
        ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) (double 3 N).space, y ∈ e.source ∧
          HasPLNormalDoubleCrossingAt (⇑e ∘ ⇑A) (A.domain ∩ (⇑A) ⁻¹' e.source)
            (⇑e '' (e.source ∩ AnnularDoubleModel.boundaryWall N)) (e y)) ∧
      (∀ R : Set E,
        IsClopen (((↑) : ↥(AnnularDoubleModel.markedBoundary N V ∩
          AnnularDoubleModel.boundaryWall N) → (double 3 N).space) ⁻¹'
            AnnularDoubleModel.markedBoundary N R) →
        MapsTo (π ∘ a) (Circle ×ˢ ({0} : Set ℝ)) R →
        MapsTo (⇑A ∘ φ) (Circle ×ˢ ({0} : Set ℝ)) (AnnularDoubleModel.markedBoundary N R)) := by
  let _ := combinatorialChartedSpace (double 3 N)
    (isCombinatorialManifold_double_succ_succ N hN)
  obtain ⟨K, hKfin, φ, hK, hKne, hφ, hKbd⟩ := exists_actual_euclidean_annular_source
  letI : Finite K.faces := hKfin
  let inverseParam : Plane → (Fin 3 → ℝ) × ℝ := Function.invFunOn φ Cylinder
  let u : Plane → F := a ∘ inverseParam
  have hinverseParam : MapsTo inverseParam K.space Cylinder := hφ.symm.bijOn.mapsTo
  have hu : IsPiecewiseAffineOn u K.space :=
    (ha.comp hφ.isPiecewiseAffineOn_invFunOn).mono_of_isPolyhedron
      (isPolyhedron_space K) (fun x hx => ⟨hx, hinverseParam hx⟩)
  have huQ : MapsTo u K.space Q.space := haQ.comp hinverseParam
  have huinj : InjOn u K.space := by
    intro x hx y hy hxy
    apply hφ.symm.bijOn.injOn hx hy
    exact hainj (hinverseParam hx) (hinverseParam hy) hxy
  have huparam (p : (Fin 3 → ℝ) × ℝ) (hp : p ∈ Cylinder) : u (φ p) = a p :=
    congrArg a (hφ.bijOn.invOn_invFunOn.1 hp)
  have hproperK : K.space ∩ (π ∘ u) ⁻¹' (boundaryComplex 3 N).space =
      (boundaryComplex 2 K).space := by
    rw [hKbd]
    apply Subset.antisymm
    · rintro x ⟨hxK, hxbd⟩
      have hends : (inverseParam x).2 = 0 ∨ (inverseParam x).2 = 1 := (hproper (inverseParam x) (hinverseParam hxK)).mp hxbd
      exact ⟨inverseParam x, ⟨(hinverseParam hxK).1, hends⟩, hφ.bijOn.invOn_invFunOn.2 hxK⟩
    · rintro x ⟨p, hp, rfl⟩
      have hpC := ends_subset_cylinder hp
      refine ⟨hφ.bijOn.mapsTo hpC, ?_⟩
      change π (u (φ p)) ∈ (boundaryComplex 3 N).space
      rw [huparam p hpC]
      exact (hproper p hpC).mpr hp.2
  have hVK : ∀ x ∈ (boundaryComplex 2 K).space,
      V ∈ 𝓝[(boundaryComplex 3 N).space] (π (u x)) := by
    intro x hx
    rw [hKbd] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    rw [huparam p (ends_subset_cylinder hp)]
    exact hV p hp
  let Z : Set Plane := φ '' Late
  have hC : IsPLSphere 1 Circle := by
    change IsPLSphere 1 (stdSimplexBoundary 2)
    rw [← simplexBoundary_stdVertices_space 1]
    exact isPLSphere_simplexBoundary_std 1
  have hZ : IsCompact Z :=
    (hC.isPolyhedron.isCompact.prod isCompact_singleton).image_of_continuousOn
      (hφ.isPiecewiseAffineOn.continuousOn.mono late_subset_cylinder)
  have hZK : Z ⊆ K.space := by
    rintro x ⟨p, hp, rfl⟩
    exact hφ.bijOn.mapsTo (late_subset_cylinder hp)
  have hclean : ∀ x ∈ Z, ∀ y ∈ K.space, π (u x) = π (u y) → x = y := by
    rintro x ⟨p, hp, rfl⟩ y hy hxy
    have hp1 : p = (p.1, (1 : ℝ)) := Prod.ext rfl hp.2
    have hsame : inverseParam y = (p.1, (1 : ℝ)) := hlate p.1 hp.1 (inverseParam y) (hinverseParam hy) (by
      calc
        π (a (inverseParam y)) = π (u y) := rfl
        _ = π (u (φ p)) := hxy.symm
        _ = π (a p) := congrArg π (huparam p (late_subset_cylinder hp))
        _ = π (a (p.1, 1)) := congrArg (π ∘ a) hp1)
    exact (congrArg φ (hsame.trans hp1.symm)).symm.trans
      (hφ.bijOn.invOn_invFunOn.2 hy)
  obtain ⟨A, u', v, hAdom, hu'PL, hu'Q, hu'inj, hvPL, hvN, hprojection,
    hval, hvproper, hAC, hAloc, hAfiber, hAproper, hAbuffer,
    hufixed, hAclean, hvV, hnormal, hregions⟩ :=
    exists_relative_normalization_of_actual_finite_cover_embedding N hN Q π hπ q hq hqval hcard
      K hK hKne u hu huQ huinj hproperK V hVK hZ hZK hclean
  have hlatefixed (z : Fin 3 → ℝ) (hz : z ∈ Circle) : u' (φ (z, 1)) = a (z, 1) :=
    (hufixed ⟨(z, 1), ⟨hz, rfl⟩, rfl⟩).trans
      (huparam (z, 1) ⟨hz, zero_le_one, le_rfl⟩)
  refine ⟨K, hKfin, φ, A, u', v, hK, hφ, hKbd, hAdom,
    hu'PL, hu'Q, hu'inj, hvPL, hvN, hprojection, hval, hvproper,
    hAC, hAloc, hAfiber, hAproper, hAbuffer, hvV, hlatefixed, ?_, ?_, hnormal, ?_⟩
  · intro z hz
    have hxK : φ (z, 1) ∈ K.space := hφ.bijOn.mapsTo ⟨hz, zero_le_one, le_rfl⟩
    calc
      (A (φ (z, 1)) : E × E × ℝ) = AnnularDoubleModel.inclusion N (v (φ (z, 1))) :=
        (hval _ hxK).symm
      _ = AnnularDoubleModel.inclusion N (π (u' (φ (z, 1)))) :=
        congrArg (AnnularDoubleModel.inclusion N) (hprojection hxK).symm
      _ = AnnularDoubleModel.inclusion N (π (a (z, 1))) := by rw [hlatefixed z hz]
  · intro z hz x hx hax
    exact (hAclean (φ (z, 1)) ⟨(z, 1), ⟨hz, rfl⟩, rfl⟩ x hx hax.symm).symm
  · intro R hR hearly p hp
    have hpE : p ∈ Ends := ⟨hp.1, Or.inl hp.2⟩
    have hpC : p ∈ Cylinder := ends_subset_cylinder hpE
    have hfront : frontier K.space = (boundaryComplex 2 K).space := by
      simpa only [boundaryComplex_eq_canonical] using
        frontier_space_eq_boundaryComplex_space_of_finrank (by simp) K hK
    apply hregions R hR (φ p)
    · rw [hfront, hKbd]
      exact ⟨p, hpE, rfl⟩
    · rw [huparam p hpC]
      exact hearly hp

end RauzyN4.AnnularNormalization
