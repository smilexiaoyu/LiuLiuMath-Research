import RauzyN4.AnnularNormalizationAtlas
import RauzyN4.AnnularWholeSourceHomotopy

/-!
Actual finite-atlas relative normalization in the closed double of a finite
three-manifold with boundary.  The distinguished second copy and its original
boundary wall are retained.  The source remains its given finite surface.
All chart supports avoid the actual protected image.  Persistent wall blocks
preserve previously normalized regions, and compactness keeps every new
double point inside the fixed finite collection of normalization regions.
-/

noncomputable section
open Set Topology Classical Metric
open scoped Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularNormalization

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000

theorem exists_relative_normal_map_on_prescribed_stars_in_actual_double
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) :
    letI := combinatorialChartedSpace (double 3 N)
      (isCombinatorialManifold_double_succ_succ N hN)
    let ι := simplicialMap N (glueEmbed₂ (boundaryComplex 3 N) id)
    let C := (Subtype.val : (double 3 N).space → E × E × ℝ) ⁻¹' (ι '' N.space)
    let Bd := (Subtype.val : (double 3 N).space → E × E × ℝ) ⁻¹'
      (ι '' (boundaryComplex 3 N).space)
    ∀ (Ks : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))) [Finite Ks.faces],
      IsCombinatorialManifoldWithBoundary 2 Ks →
      ∀ (G : FiniteSurfaceMap (double 3 N).space), G.domain = Ks.space →
      ∀ (B : Set (double 3 N).space),
      (∀ x ∈ G.domain, ∃ U ∈ 𝓝[G.domain] x, InjOn (⇑G) U) →
      (∀ y, (G.domain ∩ (⇑G) ⁻¹' {y}).encard ≤ 2) →
      (∀ z ∈ Set.range G.boundary, B ∈ 𝓝[Bd] z) →
      MapsTo (⇑G) G.domain C → G.domain ∩ (⇑G) ⁻¹' Bd = frontier G.domain →
      ∀ (T : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))),
      T.faces.Finite → T.space = G.domain → StarInj T (⇑G) →
      ∀ {Z : Set (EuclideanSpace ℝ (Fin 2))}, IsCompact Z → Z ⊆ G.domain →
      (∀ x ∈ Z, ∀ y ∈ G.domain, G x = G y → x = y) →
      ∀ {ε : ℝ}, 0 < ε →
      ∃ A : FiniteSurfaceMap (double 3 N).space,
        A.domain = G.domain ∧ MapsTo (⇑A) A.domain C ∧
        (∀ x ∈ A.domain, ∃ U ∈ 𝓝[A.domain] x, InjOn (⇑A) U) ∧
        (∀ y, (A.domain ∩ (⇑A) ⁻¹' {y}).encard ≤ 2) ∧
        A.domain ∩ (⇑A) ⁻¹' Bd = frontier A.domain ∧
        (∀ z ∈ Set.range A.boundary, B ∈ 𝓝[Bd] z) ∧ EqOn (⇑A) (⇑G) Z ∧
        (∀ y ∈ (⇑G) '' Z, (⇑A) ⁻¹' {y} = (⇑G) ⁻¹' {y}) ∧
        (∀ x ∈ G.domain, dist (A x) (G x) < ε) ∧
        (∀ y ∈ doublePointSet (⇑A) A.domain,
          ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) (double 3 N).space, y ∈ e.source ∧
            HasPLNormalDoubleCrossingAt (⇑e ∘ ⇑A) (A.domain ∩ (⇑A) ⁻¹' e.source)
              (⇑e '' (e.source ∩ Bd)) (e y)) ∧ StarInj T (⇑A) ∧
        ∃ H : C(unitInterval × G.domain, (double 3 N).space),
          (∀ x, H (0, x) = G x) ∧ (∀ x, H (1, x) = A x) ∧
          (∀ q, H q ∈ C) ∧
          (∀ q, H q ∈ Bd ↔ (q.2 : EuclideanSpace ℝ (Fin 2)) ∈ frontier G.domain) ∧
          (∀ q, (q.2 : EuclideanSpace ℝ (Fin 2)) ∈ frontier G.domain → B ∈ 𝓝[Bd] (H q)) ∧
          (∀ q, (q.2 : EuclideanSpace ℝ (Fin 2)) ∈ Z → H q = G q.2) ∧
          ∀ q, dist (H q) (G q.2) < ε := by
  let _ := combinatorialChartedSpace (double 3 N)
    (isCombinatorialManifold_double_succ_succ N hN)
  let _ : CompactSpace (double 3 N).space :=
    isCompact_iff_compactSpace.mp (isPolyhedron_space (double 3 N)).isCompact
  intro ι C Bd Ks _ hKs G hGdomain B hloc hfiber hbuffer hmapC hproper
    T hTfin hTsp hTstarG Z hZ hZG hclean ε hε
  letI : Finite T.faces := hTfin.to_subtype
  have hprotected : IsCompact ((⇑G) '' Z) :=
    hZ.image_of_continuousOn (G.continuousOn.mono hZG)
  have hDavoid : doublePointSet (⇑G) G.domain ⊆ ((⇑G) '' Z)ᶜ := by
    rintro y ⟨a, ha, b, hb, hab, hay, hby⟩ ⟨z, hz, hzy⟩
    have hza : z = a := hclean z hz a ha (hzy.trans hay.symm)
    have hzb : z = b := hclean z hz b hb (hzy.trans hby.symm)
    exact hab (hza.symm.trans hzb)
  obtain ⟨n, W, V, hWopen, hVopen, hWV, hWn, hdpG, hVavoid, hcharts⟩ :=
    exists_finiteAdaptedCover_of_isCompact Bd C (G.isCompact_doublePointSet hloc)
      hprotected.isClosed.isOpen_compl hDavoid
      (fun y U hU => exists_adaptedHalfSpaceChart_in_double N hN y U hU)
  choose ecf ℓf hecf hℓf hVclf hCf hBdf using hcharts
  obtain ⟨Qc, Cf, Bf, Eb, Eb', hQsub, hVEint, hsys⟩ :=
    exists_commonWallComplex N hN n (fun i : Fin n => V i.1)
      (fun i : Fin n => ecf i.1 i.isLt) (fun i : Fin n => ℓf i.1 i.isLt)
      (fun i : Fin n => hecf i.1 i.isLt) (fun i : Fin n => hℓf i.1 i.isLt)
      (fun i : Fin n => hCf i.1 i.isLt) (fun i : Fin n => hBdf i.1 i.isLt)
      (fun i : Fin n => hVclf i.1 i.isLt)
  have hWO : IsOpen (⋃ j, W j) := isOpen_iUnion hWopen
  have hUW : ⋃ j, W j ⊆ ⋃ j, ⋃ (_ : j < n), closure (W j) := by
    refine iUnion_subset fun j => ?_
    by_cases hj : j < n
    · exact fun x hx => mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj, subset_closure hx⟩⟩
    · rw [hWn j (not_lt.mp hj)]
      exact empty_subset _
  let ζ : ℝ := ε / ((n : ℝ) + 1)
  have hζ : 0 < ζ := div_pos hε (by positivity)
  have key : ∀ k : ℕ, ∃ (cl : FiniteSurfaceMap (double 3 N).space) (ηk : ℝ),
      cl.domain = G.domain ∧ MapsTo (⇑cl) cl.domain C ∧
        (∀ x ∈ cl.domain, ∃ U ∈ 𝓝[cl.domain] x, InjOn (⇑cl) U) ∧
        (∀ y, (cl.domain ∩ (⇑cl) ⁻¹' {y}).encard ≤ 2) ∧
        cl.domain ∩ (⇑cl) ⁻¹' Bd = frontier cl.domain ∧
        (∀ z ∈ Set.range cl.boundary, B ∈ 𝓝[Bd] z) ∧
        doublePointSet (⇑cl) cl.domain ⊆ ⋃ j, W j ∧ 0 < ηk ∧
        HasWallProductBlocks (⇑cl) cl.domain (fun i : Fin n => ecf i.1 i.isLt)
          (fun i : Fin n => ℓf i.1 i.isLt) Eb Bd C Qc
          ((↑) : (double 3 N).space → E × E × ℝ)
          (⋃ j, ⋃ (_ : j < k), closure (W j)) ηk ∧
        EqOn (⇑cl) (⇑G) Z ∧
        (∀ y ∈ (⇑G) '' Z, (⇑cl) ⁻¹' {y} = (⇑G) ⁻¹' {y}) ∧
        (∀ x ∈ G.domain, dist (cl x) (G x) ≤ (k : ℝ) * ζ) ∧ StarInj T (⇑cl) ∧
        ∃ H : C(unitInterval × G.domain, (double 3 N).space),
          (∀ x, H (0, x) = G x) ∧ (∀ x, H (1, x) = cl x) ∧
          ∀ t, SurfaceHomotopyConditions G.domain Z C Bd B (⇑G) ((k : ℝ) * ζ)
            (fun x => H (t, x)) := by
    intro k
    induction k with
    | zero =>
        refine ⟨G, 1, rfl, hmapC, hloc, hfiber, hproper, hbuffer, hdpG, one_pos, ?_,
          (fun _ _ => rfl), fun _ _ => rfl, ?_, hTstarG, ?_⟩
        · refine HasWallProductBlocks.mono (hasWallProductBlocks_empty one_pos) ?_
          exact iUnion_subset fun j => iUnion_subset fun hj => absurd hj (Nat.not_lt_zero j)
        · intro x hx
          simp only [dist_self, Nat.cast_zero, zero_mul, le_refl]
        · have hGc : Continuous (fun x : G.domain => G x) :=
            continuousOn_iff_continuous_domRestrict.mp G.continuousOn
          let H : C(unitInterval × G.domain, (double 3 N).space) :=
            ⟨fun q => G q.2, hGc.comp continuous_snd⟩
          refine ⟨H, fun _ => rfl, fun _ => rfl, ?_⟩
          intro t
          refine ⟨fun x => hmapC x.2, ?_, ?_, fun _ _ => rfl, ?_⟩
          · intro x
            constructor
            · intro hxB
              have h : (x : EuclideanSpace ℝ (Fin 2)) ∈ G.domain ∩ (⇑G) ⁻¹' Bd := ⟨x.2, hxB⟩
              rwa [hproper] at h
            · intro hxfr
              have h : (x : EuclideanSpace ℝ (Fin 2)) ∈ G.domain ∩ (⇑G) ⁻¹' Bd := hproper.symm ▸ hxfr
              exact h.2
          · intro x hxfr
            exact hbuffer _ ⟨⟨x.1, hxfr⟩, rfl⟩
          · intro x
            simp only [H, ContinuousMap.coe_mk, dist_self, Nat.cast_zero, zero_mul, le_refl]
    | succ k ih =>
        obtain ⟨cl, ηk, hdom, hclC, hclloc, hclfib, hclpr, hclbuf, hcldp, hηk,
          hwp, hfixed, hfrozenFibers, hdistOld, hclStar, GH, hGH0, hGH1, hGHcond⟩ := ih
        have hZsucc : (⋃ j, ⋃ (_ : j < k + 1), closure (W j)) ⊆
            (⋃ j, ⋃ (_ : j < k), closure (W j)) ∪ closure (W k) := by
          refine iUnion_subset fun j => iUnion_subset fun hj => ?_
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | heq
          · exact fun x hx => mem_union_left _ (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hlt, hx⟩⟩)
          · subst heq
            exact fun x hx => mem_union_right _ hx
        by_cases hk : k < n
        · have hZclosed : IsClosed (⋃ j, ⋃ (_ : j < k), closure (W j)) :=
            Set.Finite.isClosed_biUnion (Set.finite_lt_nat k) fun j _ => isClosed_closure
          have hVcl : closure (V k) ⊆ (ecf k hk).source := hVclf k hk
          have hVec : V k ⊆ (ecf k hk).source := subset_closure.trans hVcl
          obtain ⟨Rc, Lc, Ac, Ω, Nb, hRfin, hRman, hLR, hAR, hRdom, hRV, hLspace, hΩ,
            hΩcover, hΩR, hNb, hNbfr, hNbA, hAfree⟩ :=
            cl.exists_cutOutPiece_of_closure_subset Ks hKs (hdom.trans hGdomain) (V₀ := W k) (hVopen k) (hWV k)
          obtain ⟨Ok, hOkopen, hOkZ, hOkcross⟩ :=
            exists_normalCrossing_of_hasWallProductBlocks cl
              (fun i : Fin n => hecf i.1 i.isLt) (fun i : Fin n => hℓf i.1 i.isLt)
              (fun i : Fin n => hBdf i.1 i.isLt) hwp
          have hTspace : T.space = cl.domain := hTsp.trans hdom.symm
          obtain ⟨κ, δ₀, ε₀, hκ, hδ₀, hε₀, hcert₀, hconv₀, hactive₀, hbdbuf₀⟩ :=
            exists_normalizationPreparation_on_prescribedStars cl T hTfin hTspace hclStar
              hclloc hclfib hclbuf
              (hVopen k) (hWV k) (ecf k hk) hVec Rc Ac hRfin hAR hRdom hRV hAfree
          obtain ⟨δD, hδD, hDcontrol⟩ := exists_pos_doublePointSet_inter_subset
            cl.domainData.isPolyhedron.isCompact cl.continuousOn hκ isClosed_univ hWO
            (by simpa only [inter_univ] using hcldp)
          let δ := min δ₀ (min δD ζ)
          have hδ : 0 < δ := lt_min hδ₀ (lt_min hδD hζ)
          have hδδ₀ : δ ≤ δ₀ := min_le_left _ _
          have hδδD : δ ≤ δD := (min_le_right _ _).trans (min_le_left _ _)
          have hδζ : δ ≤ ζ := (min_le_right _ _).trans (min_le_right _ _)
          have hcert : ∀ g : EuclideanSpace ℝ (Fin 2) → (double 3 N).space,
              (∀ x ∈ cl.domain, dist (g x) (cl x) < δ) → StarInj T g →
                UniformInjectivityScale cl.domain g κ ∧
                  ∀ y, (cl.domain ∩ g ⁻¹' {y}).encard ≤ 2 :=
            fun g hg => hcert₀ g (fun x hx => (hg x hx).trans_le hδδ₀)
          let _ : Finite Rc.faces := hRfin.to_subtype
          have hRcCpt : IsCompact Rc.space := (isPolyhedron_space Rc).isCompact
          have hcoordCpt : IsCompact (⇑(ecf k hk) '' ((⇑cl) '' Rc.space)) :=
            (hRcCpt.image_of_continuousOn (cl.continuousOn.mono hRdom)).image_of_continuousOn
              ((ecf k hk).continuousOn.mono (by
                rintro _ ⟨x, hx, rfl⟩
                exact hVec (hRV hx)))
          have hcoordTarget : ⇑(ecf k hk) '' ((⇑cl) '' Rc.space) ⊆ (ecf k hk).target := by
            rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
            exact (ecf k hk).map_source (hVec (hRV hx))
          obtain ⟨ε₁, hε₁, hε₁close⟩ := OpenPartialHomeomorph.exists_pos_dist_symm_lt
            (ecf k hk) hcoordCpt hcoordTarget hδ
          let ε := min ε₀ ε₁
          have hε : 0 < ε := lt_min hε₀ hε₁
          have hεε₀ : ε ≤ ε₀ := min_le_left _ _
          have hεε₁ : ε ≤ ε₁ := min_le_right _ _
          have hconv : ∀ x ∈ Rc.space, ∀ z : EuclideanSpace ℝ (Fin 3),
              dist z (ecf k hk (cl x)) < ε → z ∈ ⇑(ecf k hk) '' V k ∧
                dist ((ecf k hk).symm z) (cl x) < δ := by
            intro x hx z hz
            refine ⟨(hconv₀ x hx z (hz.trans_le hεε₀)).1, ?_⟩
            have h := (hε₁close _ (mem_image_of_mem _ (mem_image_of_mem _ hx))
              z (hz.trans_le hεε₁)).2
            rwa [(ecf k hk).left_inv (hVec (hRV hx))] at h
          have hactive : ∀ x ∈ Rc.space, ∀ z : EuclideanSpace ℝ (Fin 3),
              dist z (ecf k hk (cl x)) < ε → (ecf k hk).symm z ∈ closure (W k) →
                x ∈ Rc.space \ Ac.space :=
            fun x hx z hz => hactive₀ x hx z (hz.trans_le hεε₀)
          have hbdbuf : ∀ x ∈ Rc.space ∩ frontier cl.domain,
              ∀ z : EuclideanSpace ℝ (Fin 3), dist z (ecf k hk (cl x)) < ε →
                (ecf k hk).symm z ∈ Bd → B ∈ 𝓝[Bd] ((ecf k hk).symm z) :=
            fun x hx z hz => hbdbuf₀ x hx z (hz.trans_le hεε₀)
          have hchartbuf : ∀ x ∈ Rc.space, ∀ z : EuclideanSpace ℝ (Fin 3),
              dist z (ecf k hk (cl x)) < ε → z ∈ ⇑(ecf k hk) '' V k :=
            fun x hx z hz => (hconv x hx z hz).1
          have hinjD : UniformInjectivityScale cl.domain (⇑cl) κ :=
            (hcert (⇑cl) (fun x _ => by rw [dist_self]; exact hδ) hclStar).1
          have hstk : HasStableCrossingBlocks (⇑cl) cl.domain (ecf k hk) (ℓf k hk) Bd
              ((⋃ j, ⋃ (_ : j < k), closure (W j)) ∩ closure (V k \ closure (W k))) ηk :=
            hasStableCrossingBlocks_of_wallProductBlocks hsys hwp
              cl.domainData.isPolyhedron.isCompact cl.continuousOn hclC hκ hinjD
              ⟨k, hk⟩ ((hZclosed.inter isClosed_closure).isCompact) inter_subset_left
              fun x hx => hVEint ⟨k, hk⟩ (closure_mono Set.sdiff_subset hx.2)
          obtain ⟨R, τ₀, Kt, hτ₀, hsub, hRsfin, hlinear, hKcpt, hKV, hDKint, hcontrol⟩ :=
            exists_protectedSubdivision_in_adaptedChart cl hclloc hclfib hclpr hclC
              hOkcross hZclosed hOkopen hOkZ (ecf k hk) (ℓf k hk) (hecf k hk) (hℓf k hk)
              (hVopen k) hVcl (hCf k hk) (hBdf k hk) Rc Lc Ac hRfin hRman hLR hAR hRdom
              hRV hLspace hΩ hΩR hNb hNbfr hNbA (hWV k) hAfree hstk T hTfin hTspace hclStar
              hκ hδ hε hcert hconv
          obtain ⟨τ, hτ, hτle, hstab⟩ :=
            wallProductBlocks_stable_on_fixedSubdivision cl
              (fun i : Fin n => ecf i.1 i.isLt) (fun i : Fin n => ℓf i.1 i.isLt) Eb Eb'
              ⟨k, hk⟩ hsys hclloc hclfib hclpr hclC hZclosed (hVopen k) hVcl
              (hWV k) (hVEint ⟨k, hk⟩) Rc Lc Ac R T hRfin hRdom hRV hLspace hΩ hΩcover
              hΩR hNb hNbfr hNbA hsub hRsfin hκ hδ hε hτ₀ hlinear hcert hconv hactive
              hKcpt hKV hDKint hwp
          obtain ⟨Bv, φ, hadm, hguard, hgenskel, hgenfold, hgencross⟩ :=
            exists_wallGenericVertexMap cl (fun i : Fin n => ecf i.1 i.isLt)
              (fun i : Fin n => ℓf i.1 i.isLt) Eb Eb' ⟨k, hk⟩ hsys hclpr hclC hVec
              (hVEint ⟨k, hk⟩) Rc Lc Ac hLR hAR hRdom hRV hLspace R hsub hRsfin hlinear hτ
          obtain ⟨hpl, hsmall, hfrozen, hpnonneg, hpzero, hsep, hmaps, hgK, hstarG, -, -⟩ :=
            hcontrol Bv φ (hadm.mono hτle)
          obtain ⟨cl', hdom', hglue, hglueoff⟩ :=
            exists_gluedCell_of_vertexMap_in_adaptedChart cl (hVopen k) (ecf k hk)
              (hecf k hk) hVec Rc Ac hRfin hRman hAR hRdom hRV hΩ hΩR hNb hNbfr hNbA R φ
              hsub hRsfin hfrozen hpl hmaps
          have hbridge : ⇑cl' = regionGluedMap cl (ecf k hk) R φ Rc :=
            eq_regionGluedMap_of_eqOn hglue hglueoff
          have hclose : ∀ x ∈ cl.domain, dist (cl' x) (cl x) < δ := by
            intro x _
            by_cases hxR : x ∈ Rc.space
            · rw [hglue hxR]
              exact (hconv x hxR _ (hsmall x hxR)).2
            · rw [hglueoff hxR, dist_self]
              exact hδ
          have hstarcl : StarInj T (⇑cl') := by
            rw [hbridge]
            exact hstarG
          have hinjD' : UniformInjectivityScale cl.domain (⇑cl') κ :=
            (hcert (⇑cl') hclose hstarcl).1
          have hinjG : UniformInjectivityScale cl.domain
              (regionGluedMap cl (ecf k hk) R φ Rc) κ := by
            rw [← hbridge]
            exact hinjD'
          obtain ⟨hC', hfibV, hloc', hcard', hpr', H, hH0, hH1, hHtrack⟩ :=
            exists_globalInvariants_of_gluedCell cl cl' hclpr hclC hclbuf hκ hcert hclose
              hstarcl (ecf k hk) (ℓf k hk) (hVopen k) hVec (hCf k hk) (hBdf k hk) Rc Lc Ac
              hRfin hRman hRdom hRV hLspace hΩ hΩR hNb hNbfr hNbA R φ hsub hsmall hfrozen
              hpnonneg hpzero hchartbuf hbdbuf hdom' hglue hglueoff
          have hgcont : ContinuousOn (regionGluedMap cl (ecf k hk) R φ Rc) cl.domain := by
            rw [← hbridge, ← hdom']
            exact cl'.continuousOn
          have hgfiber : ∀ y, (cl.domain ∩
              regionGluedMap cl (ecf k hk) R φ Rc ⁻¹' {y}).encard ≤ 2 := by
            intro y
            rw [← hbridge, ← hdom']
            exact hcard' y
          have hwpZ := hstab Bv φ hadm hpl hsmall hfrozen hsep hmaps hgK hstarG
          have hfree : ∀ y ∈ closure (W k),
              FreeSourceGerm R Ac (regionGluedMap cl (ecf k hk) R φ Rc) cl.domain y :=
            fun y hy => freeSourceGerm_of_mem_closure cl (ecf k hk) Rc Ac R hsub hVec hΩ
              hΩcover hΩR hNbfr hNbA hsmall hactive hsep hmaps hy
          obtain ⟨ηw, hηw, hwpW⟩ :=
            wallProductBlocks_of_wallGenericity cl (fun i : Fin n => ecf i.1 i.isLt)
              (fun i : Fin n => ℓf i.1 i.isLt) Eb Eb' ⟨k, hk⟩ hsys hclfib hclpr
              hclC hκ (hVopen k) hVcl (hWV k)
              ((hWV k).trans (subset_closure.trans (hVEint ⟨k, hk⟩))) Rc Lc Ac R Bv φ
              hRfin hRdom hRV hLspace hsub hRsfin hε hadm.2.1 hsmall hpnonneg hpzero
              hfrozen hmaps hgK hKV hinjG hgcont hgfiber hguard hfree hgenskel hgenfold
              hgencross
          have hwpNext : HasWallProductBlocks (⇑cl') cl'.domain
              (fun i : Fin n => ecf i.1 i.isLt) (fun i : Fin n => ℓf i.1 i.isLt)
              Eb Bd C Qc ((↑) : (double 3 N).space → E × E × ℝ)
              (⋃ j, ⋃ (_ : j < k + 1), closure (W j)) (min (ηk / 2) ηw) := by
            rw [hdom', hbridge]
            exact (hwpZ.union hwpW).mono hZsucc
          have hbuf' : ∀ z ∈ Set.range cl'.boundary, B ∈ 𝓝[Bd] z := by
            rintro _ ⟨x, rfl⟩
            have hx : (x : EuclideanSpace ℝ (Fin 2)) ∈ frontier cl.domain := by
              rw [← hdom']
              exact x.2
            have h1 := hHtrack 1 ⟨(x : EuclideanSpace ℝ (Fin 2)), hx⟩
            rw [hH1 ⟨(x : EuclideanSpace ℝ (Fin 2)), hx⟩] at h1
            exact h1.2
          have hdpnew : doublePointSet (⇑cl') cl'.domain ⊆ ⋃ j, W j := by
            rw [hdom']
            have h := hDcontrol (⇑cl')
              (fun x hx => (hclose x hx).trans_le hδδD) hinjD'
            simpa only [inter_univ] using h
          have hfixed' : EqOn (⇑cl') (⇑G) Z := by
            intro x hx
            have hxnot : x ∉ Rc.space := by
              intro hxR
              have hnot := hVavoid k (hRV hxR)
              apply hnot
              exact ⟨x, hx, (hfixed hx).symm⟩
            exact (hglueoff hxnot).trans (hfixed hx)
          have hfrozenFibers' : ∀ y ∈ (⇑G) '' Z,
              (⇑cl') ⁻¹' {y} = (⇑G) ⁻¹' {y} := by
            intro y hy
            have hyV : y ∉ V k := fun hyV => hVavoid k hyV hy
            exact (hfibV y hyV).trans (hfrozenFibers y hy)
          have hdistNext : ∀ x ∈ G.domain, dist (cl' x) (G x) ≤ ((k + 1 : ℕ) : ℝ) * ζ := by
            intro x hx
            calc
              dist (cl' x) (G x) ≤ dist (cl' x) (cl x) + dist (cl x) (G x) :=
                dist_triangle _ _ _
              _ ≤ ζ + (k : ℝ) * ζ :=
                add_le_add ((hclose x (hdom.symm ▸ hx)).le.trans hδζ) (hdistOld x hx)
              _ = ((k + 1 : ℕ) : ℝ) * ζ := by push_cast; ring
          have hpzeroFr : ∀ x ∈ Rc.space,
              ℓf k hk (simplicialMap R φ x) = 0 ↔ x ∈ frontier cl.domain := by
            intro x hx
            rw [hpzero x hx, hLspace]
            exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
          obtain ⟨J, hJ0, hJ1, hJoff, hJC, hJpr, hJbuf, hJdist⟩ :=
            exists_whole_source_homotopy_of_chart_perturbation cl cl' hclpr hclC hclbuf
              (ecf k hk) (ℓf k hk) hVec (hCf k hk) (hBdf k hk) Rc Ac hRfin hRV
              hΩ hΩR hNb hNbfr hNbA R φ hsmall hfrozen hpnonneg hpzeroFr hchartbuf hbdbuf
              hδ (fun x hx z hz => (hconv x hx z hz).2) hdom' hglue hglueoff
          let pull : G.domain → cl.domain := fun x => ⟨x.1, hdom.symm ▸ x.2⟩
          have hpull : Continuous pull := continuous_subtype_val.subtype_mk _
          let input : C(unitInterval × G.domain, unitInterval × cl.domain) :=
            ⟨fun q => (q.1, pull q.2), continuous_fst.prodMk (hpull.comp continuous_snd)⟩
          let J' := J.comp input
          have hJ'0 : ∀ x : G.domain, J' (0, x) = cl x := fun x => hJ0 (pull x)
          have hJ'1 : ∀ x : G.domain, J' (1, x) = cl' x := fun x => hJ1 (pull x)
          have hkstep : (k : ℝ) * ζ ≤ ((k + 1 : ℕ) : ℝ) * ζ := by
            push_cast
            nlinarith [hζ]
          have hGHnext : ∀ t, SurfaceHomotopyConditions G.domain Z C Bd B (⇑G)
              (((k + 1 : ℕ) : ℝ) * ζ) (fun x => GH (t, x)) := by
            intro t
            obtain ⟨h1, h2, h3, h4, h5⟩ := hGHcond t
            exact ⟨h1, h2, h3, h4, fun x => (h5 x).trans hkstep⟩
          have hJnext : ∀ t, SurfaceHomotopyConditions G.domain Z C Bd B (⇑G)
              (((k + 1 : ℕ) : ℝ) * ζ) (fun x => J' (t, x)) := by
            intro t
            refine ⟨fun x => hJC (t, pull x), ?_, ?_, ?_, ?_⟩
            · intro x
              change J (t, pull x) ∈ Bd ↔
                (x : EuclideanSpace ℝ (Fin 2)) ∈ frontier G.domain
              have h := hJpr (t, pull x)
              change J (t, pull x) ∈ Bd ↔
                (x : EuclideanSpace ℝ (Fin 2)) ∈ frontier cl.domain at h
              exact h.trans (show
                (x : EuclideanSpace ℝ (Fin 2)) ∈ frontier cl.domain ↔
                  (x : EuclideanSpace ℝ (Fin 2)) ∈ frontier G.domain by rw [hdom])
            · intro x hxfr
              apply hJbuf (t, pull x)
              simpa only [hdom] using hxfr
            · intro x hxZ
              have hxnot : (x : EuclideanSpace ℝ (Fin 2)) ∉ Rc.space := by
                intro hxR
                exact hVavoid k (hRV hxR) ⟨x.1, hxZ, (hfixed hxZ).symm⟩
              exact (hJoff (t, pull x) hxnot).trans (hfixed hxZ)
            · intro x
              calc
                dist (J' (t, x)) (G x) ≤ dist (J' (t, x)) (cl x) + dist (cl x) (G x) :=
                  dist_triangle _ _ _
                _ ≤ ζ + (k : ℝ) * ζ :=
                  add_le_add ((hJdist (t, pull x)).le.trans hδζ) (hdistOld x.1 x.2)
                _ = ((k + 1 : ℕ) : ℝ) * ζ := by push_cast; ring
          obtain ⟨KH, hKH0, hKH1, hKHcond⟩ := exists_concat_with_pointwise_property GH J'
            hGH0 hGH1 hJ'0 hJ'1
            (SurfaceHomotopyConditions G.domain Z C Bd B (⇑G) (((k + 1 : ℕ) : ℝ) * ζ))
            hGHnext hJnext
          exact ⟨cl', min (ηk / 2) ηw, hdom'.trans hdom, hC', hloc', hcard', hpr',
            hbuf', hdpnew, lt_min (by linarith) hηw, hwpNext, hfixed', hfrozenFibers', hdistNext, hstarcl, KH, hKH0, hKH1, hKHcond⟩
        · refine ⟨cl, ηk, hdom, hclC, hclloc, hclfib, hclpr, hclbuf, hcldp, hηk,
            hwp.mono ?_, hfixed, hfrozenFibers, ?_, hclStar, GH, hGH0, hGH1, ?_⟩
          · refine iUnion_subset fun j => iUnion_subset fun hj => ?_
            by_cases hjk : j < k
            · exact fun x hx => mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hjk, hx⟩⟩
            · rw [hWn j (by omega), closure_empty]
              exact empty_subset _
          · intro x hx
            have h := hdistOld x hx
            have hkstep : (k : ℝ) * ζ ≤ ((k + 1 : ℕ) : ℝ) * ζ := by
              push_cast
              nlinarith [hζ]
            exact h.trans hkstep
          · intro t
            obtain ⟨h1, h2, h3, h4, h5⟩ := hGHcond t
            refine ⟨h1, h2, h3, h4, fun x => (h5 x).trans ?_⟩
            push_cast
            nlinarith [hζ]
  obtain ⟨A, ηn, hdom, hAC, hAloc, hAfib, hApr, hAbuf, hAdp, hηn, hAwp,
    hfixed, hfrozenFibers, hdist, hAstar, H, hH0, hH1, hHcond⟩ := key n
  obtain ⟨On, hOn, hOnZ, hAcross⟩ :=
    exists_normalCrossing_of_hasWallProductBlocks A
      (fun i : Fin n => hecf i.1 i.isLt) (fun i : Fin n => hℓf i.1 i.isLt)
      (fun i : Fin n => hBdf i.1 i.isLt) hAwp
  have hbudget : (n : ℝ) * ζ < ε := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    dsimp only [ζ]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hn).mpr
    nlinarith
  refine ⟨A, hdom, hAC, hAloc, hAfib, hApr, hAbuf, hfixed, hfrozenFibers, ?_, ?_, hAstar, ?_⟩
  · intro x hx
    exact (hdist x hx).trans_lt hbudget
  · intro y hy
    exact hAcross y ⟨hy, hOnZ (hUW (hAdp hy))⟩
  · refine ⟨H, hH0, hH1, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨t, x⟩
      exact (hHcond t).1 x
    · rintro ⟨t, x⟩
      exact (hHcond t).2.1 x
    · rintro ⟨t, x⟩ hxfr
      exact (hHcond t).2.2.1 x hxfr
    · rintro ⟨t, x⟩ hxZ
      exact (hHcond t).2.2.2.1 x hxZ
    · rintro ⟨t, x⟩
      exact ((hHcond t).2.2.2.2 x).trans_lt hbudget

/-- The source injectivity scale is chosen before the requested error.
This quantifier order allows the actual lifted embedding to be retained
using compactness, without assuming C0 openness of embeddings. -/
theorem exists_uniform_relative_normalizations_in_actual_double
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) :
    letI := combinatorialChartedSpace (double 3 N)
      (isCombinatorialManifold_double_succ_succ N hN)
    let ι := simplicialMap N (glueEmbed₂ (boundaryComplex 3 N) id)
    let C := (Subtype.val : (double 3 N).space → E × E × ℝ) ⁻¹' (ι '' N.space)
    let Bd := (Subtype.val : (double 3 N).space → E × E × ℝ) ⁻¹'
      (ι '' (boundaryComplex 3 N).space)
    ∀ (Ks : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))) [Finite Ks.faces],
      IsCombinatorialManifoldWithBoundary 2 Ks →
      ∀ (G : FiniteSurfaceMap (double 3 N).space), G.domain = Ks.space →
      ∀ (B : Set (double 3 N).space),
      (∀ x ∈ G.domain, ∃ U ∈ 𝓝[G.domain] x, InjOn (⇑G) U) →
      (∀ y, (G.domain ∩ (⇑G) ⁻¹' {y}).encard ≤ 2) →
      (∀ z ∈ Set.range G.boundary, B ∈ 𝓝[Bd] z) →
      MapsTo (⇑G) G.domain C → G.domain ∩ (⇑G) ⁻¹' Bd = frontier G.domain →
      ∀ {Z : Set (EuclideanSpace ℝ (Fin 2))}, IsCompact Z → Z ⊆ G.domain →
      (∀ x ∈ Z, ∀ y ∈ G.domain, G x = G y → x = y) →
      ∃ κ : ℝ, 0 < κ ∧ ∀ {ε : ℝ}, 0 < ε →
      ∃ A : FiniteSurfaceMap (double 3 N).space,
        A.domain = G.domain ∧ MapsTo (⇑A) A.domain C ∧
        (∀ x ∈ A.domain, ∃ U ∈ 𝓝[A.domain] x, InjOn (⇑A) U) ∧
        (∀ y, (A.domain ∩ (⇑A) ⁻¹' {y}).encard ≤ 2) ∧
        A.domain ∩ (⇑A) ⁻¹' Bd = frontier A.domain ∧
        (∀ z ∈ Set.range A.boundary, B ∈ 𝓝[Bd] z) ∧ EqOn (⇑A) (⇑G) Z ∧
        (∀ y ∈ (⇑G) '' Z, (⇑A) ⁻¹' {y} = (⇑G) ⁻¹' {y}) ∧
        (∀ x ∈ G.domain, dist (A x) (G x) < ε) ∧
        (∀ y ∈ doublePointSet (⇑A) A.domain,
          ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) (double 3 N).space, y ∈ e.source ∧
            HasPLNormalDoubleCrossingAt (⇑e ∘ ⇑A) (A.domain ∩ (⇑A) ⁻¹' e.source)
              (⇑e '' (e.source ∩ Bd)) (e y)) ∧ UniformInjectivityScale G.domain (⇑A) κ ∧
        ∃ H : C(unitInterval × G.domain, (double 3 N).space),
          (∀ x, H (0, x) = G x) ∧ (∀ x, H (1, x) = A x) ∧
          (∀ q, H q ∈ C) ∧
          (∀ q, H q ∈ Bd ↔ (q.2 : EuclideanSpace ℝ (Fin 2)) ∈ frontier G.domain) ∧
          (∀ q, (q.2 : EuclideanSpace ℝ (Fin 2)) ∈ frontier G.domain → B ∈ 𝓝[Bd] (H q)) ∧
          (∀ q, (q.2 : EuclideanSpace ℝ (Fin 2)) ∈ Z → H q = G q.2) ∧
          ∀ q, dist (H q) (G q.2) < ε := by
  let _ := combinatorialChartedSpace (double 3 N)
    (isCombinatorialManifold_double_succ_succ N hN)
  intro ι C Bd Ks _ hKs G hGdomain B hloc hfiber hbuffer hmapC hproper Z hZ hZG hclean
  have hlocKs : IsLocallyInjective (Ks.space.domRestrict (⇑G)) := by
    rw [← hGdomain]
    exact Covering.isLocallyInjective_domRestrict_iff.mpr hloc
  obtain ⟨T, hTK, hTfin, hTstar⟩ := exists_isSubdivision_injOn_starComplex Ks (⇑G) hlocKs
  letI : Finite T.faces := hTfin.to_subtype
  have hTsp : T.space = G.domain := hTK.space_eq.trans hGdomain.symm
  obtain ⟨κ, hκ, hκinj⟩ :=
    exists_pos_eq_of_dist_lt_of_injOn_starComplex (F := (double 3 N).space) T
  refine ⟨κ, hκ, fun {ε} hε => ?_⟩
  obtain ⟨A, hdom, hAC, hAloc, hAfib, hApr, hAbuf, hfixed, hFibers,
    hclose, hnormal, hAstar, H, hH0, hH1, hHC, hHpr, hHB, hHZ, hHclose⟩ :=
    exists_relative_normal_map_on_prescribed_stars_in_actual_double N hN Ks hKs G hGdomain B
      hloc hfiber hbuffer hmapC hproper T hTfin hTsp hTstar hZ hZG hclean hε
  have hscale : UniformInjectivityScale G.domain (⇑A) κ := by
    rw [← hTsp]
    exact hκinj (⇑A) hAstar
  exact ⟨A, hdom, hAC, hAloc, hAfib, hApr, hAbuf, hfixed, hFibers, hclose, hnormal,
    hscale, H, hH0, hH1, hHC, hHpr, hHB, hHZ, hHclose⟩

end RauzyN4.AnnularNormalization
