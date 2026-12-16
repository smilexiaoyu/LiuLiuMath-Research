import RauzyN4.FiniteSurfaceMap

/-!
The actual double-point set of a normal finite surface map is an
internally constructed finite PL one-manifold.  Its actual boundary
is exactly the double values on the marked target wall.  The source
is its given regular closed planar polyhedron, including annuli.

The local recognition proofs below adapt the finite constructions of
DifferentialGeometry contributors (Apache 2.0) without a disk assumption.
-/
noncomputable section
open Set Topology Classical Filter
open scoped Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularNormalization

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

universe u

section InitialChartGerm
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : FiniteSurfaceMap M} {BdM : Set M}

theorem FiniteSurfaceMap.mem_interior_domain_of_image_inter_boundary
    (himage : D '' D.domain ∩ BdM = Set.range D.boundary) {y : M} (hyBd : y ∉ BdM)
    {x : EuclideanSpace ℝ (Fin 2)} (hxdom : x ∈ D.domain) (hxy : D x = y) :
    x ∈ interior D.domain := by
  by_contra hxnot
  have hxfront : x ∈ frontier D.domain := (mem_frontier_iff_notMem_interior hxdom).mpr hxnot
  have hmemrange : D x ∈ Set.range D.boundary := ⟨⟨x, hxfront⟩, rfl⟩
  rw [← himage] at hmemrange
  exact hyBd (hxy ▸ hmemrange.2)


theorem FiniteSurfaceMap.exists_twoSidedCrossing_of_notMem_boundary
    (himage : D '' D.domain ∩ BdM = Set.range D.boundary)
    (hcross : ∀ y ∈ doublePointSet D D.domain,
      ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
        HasPLNormalDoubleCrossingAt (e ∘ D) (D.domain ∩ D ⁻¹' e.source)
          (e '' (e.source ∩ BdM)) (e y))
    {y : M} (hy : y ∈ doublePointSet D D.domain) (hyBd : y ∉ BdM) :
    ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
      HasPLTwoSidedDoubleCrossingAt (e ∘ D) (D.domain ∩ D ⁻¹' e.source) (e y) := by
  obtain ⟨e, he, hye, hc⟩ := hcross y hy
  refine ⟨e, he, hye, ?_⟩
  rcases hc with ⟨hmem, -⟩ | ⟨-, hdouble⟩
  · exfalso
    obtain ⟨z, ⟨hzsrc, hzBd⟩, hze⟩ := hmem
    exact hyBd (e.injOn hzsrc hye hze ▸ hzBd)
  · have hEdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
    refine hdouble.hasPLTwoSidedDoubleCrossingAt hEdim ?_
    rintro x ⟨⟨hxdom, hxsrc⟩, hxy⟩
    have hxy' : e (D x) = e y := hxy
    have hxDy : D x = y := e.injOn hxsrc hye hxy'
    have hxint : x ∈ interior D.domain :=
      FiniteSurfaceMap.mem_interior_domain_of_image_inter_boundary himage hyBd hxdom hxDy
    have hdomnhds : D.domain ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hxint
    have hcont : ContinuousAt D x := (D.continuousOn x hxdom).continuousAt hdomnhds
    have hpre : D ⁻¹' e.source ∈ 𝓝 x := hcont (e.open_source.mem_nhds hxsrc)
    exact mem_interior_iff_mem_nhds.mpr (Filter.inter_mem hdomnhds hpre)


theorem FiniteSurfaceMap.exists_boundaryCrossing_of_mem_boundary
    (hcross : ∀ y ∈ doublePointSet D D.domain,
      ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
        HasPLNormalDoubleCrossingAt (e ∘ D) (D.domain ∩ D ⁻¹' e.source)
          (e '' (e.source ∩ BdM)) (e y))
    {y : M} (hy : y ∈ doublePointSet D D.domain) (hyBd : y ∈ BdM) :
    ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
      ∃ N : Set (EuclideanSpace ℝ (Fin 3)),
        HasPLBoundaryDoubleCrossingAt (e ∘ D) (D.domain ∩ D ⁻¹' e.source) N (e y) := by
  obtain ⟨e, he, hye, hc⟩ := hcross y hy
  refine ⟨e, he, hye, ?_⟩
  rcases hc with ⟨-, N, hb⟩ | ⟨hnot, -⟩
  · exact ⟨N, hb⟩
  · exact (hnot ⟨y, ⟨hye, hyBd⟩, rfl⟩).elim


theorem FiniteSurfaceMap.exists_chart_germ_doublePointSet
    (himage : D '' D.domain ∩ BdM = Set.range D.boundary)
    (hcross : ∀ y ∈ doublePointSet D D.domain,
      ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
        HasPLNormalDoubleCrossingAt (e ∘ D) (D.domain ∩ D ⁻¹' e.source)
          (e '' (e.source ∩ BdM)) (e y))
    {y : M} (hy : y ∈ doublePointSet D D.domain) :
    ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
      ∃ (h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (L : Submodule ℝ (EuclideanSpace ℝ (Fin 3))),
        Module.finrank ℝ L = 1 ∧ h (e y) = 0 ∧
          (∃ U V : Set (EuclideanSpace ℝ (Fin 3)),
            IsOpen U ∧ IsOpen V ∧ e y ∈ U ∧ IsPLHomeomorphOn h U V) ∧
            ((y ∉ BdM ∧ ∀ᶠ z in 𝓝 (e y),
                (z ∈ e '' (doublePointSet D D.domain ∩ e.source) ↔ h z ∈ L)) ∨
              (y ∈ BdM ∧ ∃ ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ, (∃ u ∈ L, ℓ u = 1) ∧
                ∀ᶠ z in 𝓝 (e y),
                  (z ∈ e '' (doublePointSet D D.domain ∩ e.source) ↔
                    h z ∈ L ∧ 0 ≤ ℓ (h z)))) := by
  by_cases hyBd : y ∈ BdM
  · obtain ⟨e, he, hye, N, hb⟩ :=
      FiniteSurfaceMap.exists_boundaryCrossing_of_mem_boundary hcross hy hyBd
    obtain ⟨h, L, ℓ, hLdim, hh0, hu, hPL, -, hgerm⟩ :=
      hb.exists_eventually_mem_doublePointSet_iff_mem_halfLine
    have hset := doublePointSet_comp_openPartialHomeomorph
      (D : EuclideanSpace ℝ (Fin 2) → M) D.domain e
    refine ⟨e, he, hye, h, L, hLdim, hh0, hPL, Or.inr ⟨hyBd, ℓ, hu, ?_⟩⟩
    filter_upwards [hgerm] with z hz
    rw [← hset]
    exact hz
  · obtain ⟨e, he, hye, htwo⟩ :=
      FiniteSurfaceMap.exists_twoSidedCrossing_of_notMem_boundary himage hcross hy hyBd
    obtain ⟨h, L, hLdim, hh0, hPL, hgerm⟩ :=
      htwo.exists_eventually_mem_doublePointSet_iff_mem_line
    have hset := doublePointSet_comp_openPartialHomeomorph
      (D : EuclideanSpace ℝ (Fin 2) → M) D.domain e
    refine ⟨e, he, hye, h, L, hLdim, hh0, hPL, Or.inl ⟨hyBd, ?_⟩⟩
    filter_upwards [hgerm] with z hz
    rw [← hset]
    exact hz

end InitialChartGerm

theorem FiniteSurfaceMap.isPolyhedron_image_doublePointSet {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (K : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] (hK : IsCombinatorialManifold 3 K) :
    letI := combinatorialChartedSpace K hK
    ∀ D : FiniteSurfaceMap K.space,
      (∀ x ∈ D.domain, ∃ U ∈ 𝓝[D.domain] x, Set.InjOn D U) →
        IsPolyhedron (Subtype.val '' doublePointSet D D.domain) := by
  let _ := combinatorialChartedSpace K hK
  intro D hloc
  have hval : IsPiecewiseAffineOn ((Subtype.val : K.space → E) ∘ D.toFun) D.domain :=
    isPiecewiseAffineOn_val_comp_of_isPLOn K hK D.domain D.toFun D.isPLOn
  have hlocval :
      IsLocallyInjective (D.domain.domRestrict ((Subtype.val : K.space → E) ∘ D.toFun)) := by
    refine Covering.isLocallyInjective_domRestrict_iff.mpr ?_
    intro x hx
    obtain ⟨U, hU, hinj⟩ := hloc x hx
    exact ⟨U, hU, fun a ha b hb hab => hinj ha hb (Subtype.ext hab)⟩
  have heq : Subtype.val '' doublePointSet D D.domain
      = doublePointSet ((Subtype.val : K.space → E) ∘ D.toFun) D.domain :=
    (doublePointSet_comp_of_injOn D.toFun Subtype.val D.domain
      Subtype.val_injective.injOn).symm
  rw [heq]
  exact hval.isPolyhedron_doublePointSet D.domainData.isPolyhedron hlocval

section ChartGerm
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : FiniteSurfaceMap M} {BdM : Set M}
theorem FiniteSurfaceMap.exists_chart_ray_germ_doublePointSet
    (himage : D '' D.domain ∩ BdM = Set.range D.boundary)
    (hcross : ∀ y ∈ doublePointSet D D.domain,
      ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
        HasPLNormalDoubleCrossingAt (e ∘ D) (D.domain ∩ D ⁻¹' e.source)
          (e '' (e.source ∩ BdM)) (e y))
    {y : M} (hy : y ∈ doublePointSet D D.domain) :
    ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
      ∃ (hmap : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (u : EuclideanSpace ℝ (Fin 3)) (U V W : Set (EuclideanSpace ℝ (Fin 3))),
        u ≠ 0 ∧ IsOpen U ∧ IsOpen V ∧ IsOpen W ∧ e y ∈ U ∧ e y ∈ W ∧
          IsPLHomeomorphOn hmap U V ∧ hmap (e y) = 0 ∧
            ∀ w ∈ W, (w ∈ e '' (doublePointSet D D.domain ∩ e.source) ↔
              ∃ t : ℝ, (y ∈ BdM → 0 ≤ t) ∧ hmap w = t • u) := by
  obtain ⟨e, he, hye, hmap, L, hLdim, hh0, ⟨U, V, hU, hV, hyU, hPL⟩, hcase⟩ :=
    FiniteSurfaceMap.exists_chart_germ_doublePointSet himage hcross hy
  rcases hcase with ⟨hyB, hgerm⟩ | ⟨hyB, ℓ, ⟨u, huL, hℓu⟩, hgerm⟩
  · obtain ⟨u, huL, hu0⟩ := exists_ne_zero_mem_of_finrank_eq_one hLdim
    have hspan : (ℝ ∙ u) = L := eq_span_singleton_of_finrank_eq_one hLdim huL hu0
    obtain ⟨W, hWsub, hW, hyW⟩ := mem_nhds_iff.mp hgerm
    refine ⟨e, he, hye, hmap, u, U, V, W, hu0, hU, hV, hW, hyU, hyW, hPL, hh0, ?_⟩
    intro w hwW
    have hiff : w ∈ e '' (doublePointSet D D.domain ∩ e.source) ↔ hmap w ∈ L := hWsub hwW
    rw [hiff, ← hspan, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t, fun hmem => absurd hmem hyB, ht.symm⟩
    · rintro ⟨t, -, ht⟩
      exact ⟨t, ht.symm⟩
  · have hu0 : u ≠ 0 := by
      intro hzero
      rw [hzero, map_zero] at hℓu
      exact zero_ne_one hℓu
    have hspan : (ℝ ∙ u) = L := eq_span_singleton_of_finrank_eq_one hLdim huL hu0
    obtain ⟨W, hWsub, hW, hyW⟩ := mem_nhds_iff.mp hgerm
    refine ⟨e, he, hye, hmap, u, U, V, W, hu0, hU, hV, hW, hyU, hyW, hPL, hh0, ?_⟩
    intro w hwW
    have hiff : w ∈ e '' (doublePointSet D D.domain ∩ e.source) ↔
        hmap w ∈ L ∧ 0 ≤ ℓ (hmap w) := hWsub hwW
    rw [hiff]
    constructor
    · rintro ⟨hmem, hnonneg⟩
      rw [← hspan, Submodule.mem_span_singleton] at hmem
      obtain ⟨t, ht⟩ := hmem
      refine ⟨t, fun _ => ?_, ht.symm⟩
      rw [← ht, map_smul, hℓu, smul_eq_mul, mul_one] at hnonneg
      exact hnonneg
    · rintro ⟨t, hnonneg, ht⟩
      have htge : 0 ≤ t := hnonneg hyB
      refine ⟨?_, ?_⟩
      · rw [ht, ← hspan, Submodule.mem_span_singleton]
        exact ⟨t, rfl⟩
      · rw [ht, map_smul, hℓu, smul_eq_mul, mul_one]
        exact htge
end ChartGerm
section Ambient
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
open Classical in
theorem FiniteSurfaceMap.exists_ambient_ray_germ_doublePointSet
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsCombinatorialManifold 3 K) :
    letI := combinatorialChartedSpace K hK
    ∀ (D : FiniteSurfaceMap K.space) (BdM : Set K.space),
      D '' D.domain ∩ BdM = Set.range D.boundary →
      (∀ y ∈ doublePointSet D D.domain,
        ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) K.space, y ∈ e.source ∧
          HasPLNormalDoubleCrossingAt (e ∘ D) (D.domain ∩ D ⁻¹' e.source)
            (e '' (e.source ∩ BdM)) (e y)) →
      ∀ x ∈ Subtype.val '' doublePointSet D D.domain,
        ∃ (g : E → EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 3)) (N : Set E),
          u ≠ 0 ∧ IsOpen N ∧ x ∈ N ∧ g x = 0 ∧
            IsPLHomeomorphOn g (N ∩ K.space) (g '' (N ∩ K.space)) ∧
              IsOpen (g '' (N ∩ K.space)) ∧
                ∀ z ∈ N, (z ∈ Subtype.val '' doublePointSet D D.domain ↔
                  z ∈ K.space ∧ ∃ t : ℝ,
                    (x ∈ Subtype.val '' BdM → 0 ≤ t) ∧ g z = t • u) := by
  let _ := combinatorialChartedSpace K hK
  intro D BdM himage hcross x hx
  obtain ⟨y, hyD, rfl⟩ := hx
  obtain ⟨e, he, hye, hmap, u, U, V, W, hu0, hU, hV, hW, hyU, hyW, hPL, hh0, hgerm⟩ :=
    FiniteSurfaceMap.exists_chart_ray_germ_doublePointSet himage hcross hyD
  obtain ⟨p, hp, hpe⟩ := mem_combinatorialChartedSpace_atlas K hK he
  obtain ⟨eb, hebdef⟩ :
      ∃ f : E → EuclideanSpace ℝ (Fin 3),
        f = fun q => if hq : q ∈ K.space then (e ⟨q, hq⟩ : EuclideanSpace ℝ (Fin 3)) else 0 :=
    ⟨_, rfl⟩
  have hebval : ∀ q : K.space, eb (q : E) = e q := by
    intro q
    rw [hebdef]
    exact dif_pos q.2
  have hpa0 : IsPiecewiseAffineOn eb (Subtype.val '' e.source) := by
    rw [hebdef, hpe]
    exact isPiecewiseAffineOn_vertexChart K hp (hK.isPLSphere_link hp)
  have hpa0symm : IsPiecewiseAffineOn (fun w => ((e.symm w : K.space) : E)) e.target := by
    rw [hpe]
    exact isPiecewiseAffineOn_vertexChart_symm K hp (hK.isPLSphere_link hp)
  have hAopen : IsOpen (e.source ∩ e ⁻¹' (U ∩ W)) := e.isOpen_inter_preimage (hU.inter hW)
  obtain ⟨O, hOopen, hOA⟩ := isOpen_induced_iff.mp hAopen
  have hvalA : Subtype.val '' (e.source ∩ e ⁻¹' (U ∩ W)) = O ∩ K.space := by
    rw [← hOA, Subtype.image_preimage_coe]
    exact inter_comm _ _
  have hmemA : ∀ z ∈ O ∩ K.space, ∃ q : K.space, (q : E) = z ∧
      q ∈ e.source ∧ e q ∈ U ∧ e q ∈ W := by
    intro z hz
    rw [← hvalA] at hz
    obtain ⟨q, hq, hqz⟩ := hz
    exact ⟨q, hqz, hq.1, hq.2.1, hq.2.2⟩
  have hyO : (y : E) ∈ O ∩ K.space := by
    rw [← hvalA]
    exact ⟨y, ⟨hye, hyU, hyW⟩, rfl⟩
  have hsetEq : (Subtype.val '' e.source ∩ eb ⁻¹' U) ∩ O = O ∩ K.space := by
    apply Subset.antisymm
    · rintro z ⟨⟨⟨q, -, rfl⟩, -⟩, hzO⟩
      exact ⟨hzO, q.2⟩
    · intro z hz
      obtain ⟨q, hqz, hqsrc, hqU, -⟩ := hmemA z hz
      refine ⟨⟨⟨q, hqsrc, hqz⟩, ?_⟩, hz.1⟩
      change eb z ∈ U
      rw [← hqz, hebval q]
      exact hqU
  have hpa : IsPiecewiseAffineOn (hmap ∘ eb) (O ∩ K.space) := by
    rw [← hsetEq]
    exact (hPL.isPiecewiseAffineOn.comp hpa0).inter_of_isOpen hOopen
  have hinj : InjOn (hmap ∘ eb) (O ∩ K.space) := by
    intro a ha b hb hab
    obtain ⟨qa, hqa, hqasrc, hqaU, -⟩ := hmemA a ha
    obtain ⟨qb, hqb, hqbsrc, hqbU, -⟩ := hmemA b hb
    have hea : eb a = e qa := by rw [← hqa, hebval qa]
    have heb : eb b = e qb := by rw [← hqb, hebval qb]
    have hab' : hmap (e qa) = hmap (e qb) := by
      rw [← hea, ← heb]
      exact hab
    have hqab : qa = qb := e.injOn hqasrc hqbsrc (hPL.bijOn.injOn hqaU hqbU hab')
    rw [← hqa, ← hqb, hqab]
  have hebimg : eb '' (O ∩ K.space) = e '' (e.source ∩ e ⁻¹' (U ∩ W)) := by
    apply Subset.antisymm
    · rintro w ⟨z, hz, rfl⟩
      obtain ⟨q, hqz, hqsrc, hqU, hqW⟩ := hmemA z hz
      exact ⟨q, ⟨hqsrc, hqU, hqW⟩, by rw [← hqz, hebval q]⟩
    · rintro w ⟨q, hq, rfl⟩
      refine ⟨(q : E), ?_, hebval q⟩
      rw [← hvalA]
      exact ⟨q, hq, rfl⟩
  have himg : (hmap ∘ eb) '' (O ∩ K.space) = hmap '' (e '' (e.source ∩ e ⁻¹' (U ∩ W))) := by
    rw [image_comp, hebimg]
  have hAsubU : e '' (e.source ∩ e ⁻¹' (U ∩ W)) ⊆ U := by
    rintro _ ⟨q, hq, rfl⟩
    exact hq.2.1
  have hopenimg : IsOpen ((hmap ∘ eb) '' (O ∩ K.space)) := by
    rw [himg]
    exact hPL.isOpen_image_of_isOpen hV
      (e.isOpen_image_of_subset_source hAopen inter_subset_left) hAsubU
  have hinvU : ∀ z ∈ O ∩ K.space, ∀ q : K.space, (q : E) = z → q ∈ e.source →
      Function.invFunOn hmap U ((hmap ∘ eb) z) = e q := by
    intro z hz q hqz hqsrc
    obtain ⟨q', hq'z, hq'src, hq'U, -⟩ := hmemA z hz
    have hqq' : q = q' := Subtype.ext (hqz.trans hq'z.symm)
    subst hqq'
    have hexists : ∃ a ∈ U, hmap a = (hmap ∘ eb) z := by
      refine ⟨e q, hq'U, ?_⟩
      change hmap (e q) = hmap (eb z)
      rw [← hqz, hebval q]
    have hmem := Function.invFunOn_mem hexists
    have heq := Function.invFunOn_eq hexists
    refine hPL.bijOn.injOn hmem hq'U ?_
    rw [heq]
    change hmap (eb z) = hmap (e q)
    rw [← hqz, hebval q]
  have hinvpa : IsPiecewiseAffineOn (Function.invFunOn (hmap ∘ eb) (O ∩ K.space))
      ((hmap ∘ eb) '' (O ∩ K.space)) := by
    have h2 := hpa0symm.comp hPL.isPiecewiseAffineOn_invFunOn
    have hsub : (hmap ∘ eb) '' (O ∩ K.space) ⊆
        V ∩ Function.invFunOn hmap U ⁻¹' e.target := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨q, hqz, hqsrc, hqU, -⟩ := hmemA z hz
      constructor
      · have : (hmap ∘ eb) z = hmap (e q) := by
          change hmap (eb z) = hmap (e q)
          rw [← hqz, hebval q]
        rw [this]
        exact hPL.bijOn.mapsTo hqU
      · change Function.invFunOn hmap U ((hmap ∘ eb) z) ∈ e.target
        rw [hinvU z hz q hqz hqsrc]
        exact e.map_source hqsrc
    have h3 := h2.inter_of_isOpen hopenimg
    rw [inter_eq_right.mpr hsub] at h3
    refine h3.congr fun w hw => ?_
    obtain ⟨z, hz, rfl⟩ := hw
    obtain ⟨q, hqz, hqsrc, hqU, -⟩ := hmemA z hz
    have hfix : Function.invFunOn (hmap ∘ eb) (O ∩ K.space) ((hmap ∘ eb) z) = z := by
      have hexists : ∃ a ∈ O ∩ K.space, (hmap ∘ eb) a = (hmap ∘ eb) z := ⟨z, hz, rfl⟩
      exact hinj (Function.invFunOn_mem hexists) hz (Function.invFunOn_eq hexists)
    rw [hfix]
    change z = ((e.symm (Function.invFunOn hmap U ((hmap ∘ eb) z)) : K.space) : E)
    rw [hinvU z hz q hqz hqsrc, e.left_inv hqsrc, hqz]
  have hPLg : IsPLHomeomorphOn (hmap ∘ eb) (O ∩ K.space) ((hmap ∘ eb) '' (O ∩ K.space)) :=
    ⟨hinj.bijOn_image, hpa, hinvpa⟩
  have hBd : ((y : E) ∈ Subtype.val '' BdM) ↔ y ∈ BdM := by
    constructor
    · rintro ⟨z, hz, hzy⟩
      exact Subtype.val_injective hzy ▸ hz
    · intro h
      exact ⟨y, h, rfl⟩
  refine ⟨hmap ∘ eb, u, O, hu0, hOopen, hyO.1, ?_, hPLg, hopenimg, ?_⟩
  · change hmap (eb (y : E)) = 0
    rw [hebval y]
    exact hh0
  · intro z hzO
    by_cases hzK : z ∈ K.space
    · obtain ⟨q, hqz, hqsrc, -, hqW⟩ := hmemA z ⟨hzO, hzK⟩
      have hleft : (z ∈ Subtype.val '' doublePointSet D D.domain) ↔
          q ∈ doublePointSet D D.domain := by
        constructor
        · rintro ⟨w, hw, hwz⟩
          have : w = q := Subtype.ext (hwz.trans hqz.symm)
          exact this ▸ hw
        · intro h
          exact ⟨q, h, hqz⟩
      have hchart : (e q ∈ e '' (doublePointSet D D.domain ∩ e.source)) ↔
          q ∈ doublePointSet D D.domain := by
        constructor
        · rintro ⟨w, hw, hwq⟩
          have : w = q := e.injOn hw.2 hqsrc hwq
          exact this ▸ hw.1
        · intro h
          exact ⟨q, ⟨h, hqsrc⟩, rfl⟩
      rw [hleft, ← hchart, hgerm (e q) hqW]
      constructor
      · rintro ⟨t, ht, hteq⟩
        refine ⟨hzK, t, fun hmem => ht (hBd.mp hmem), ?_⟩
        change hmap (eb z) = t • u
        rw [← hqz, hebval q]
        exact hteq
      · rintro ⟨-, t, ht, hteq⟩
        refine ⟨t, fun hmem => ht (hBd.mpr hmem), ?_⟩
        change hmap (eb z) = t • u at hteq
        rw [← hqz, hebval q] at hteq
        exact hteq
    · constructor
      · rintro ⟨w, -, hwz⟩
        exact absurd (hwz ▸ w.2) hzK
      · rintro ⟨hz, -⟩
        exact absurd hz hzK
open Classical in
theorem FiniteSurfaceMap.card_le_two_of_space_eq_image_doublePointSet
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsCombinatorialManifold 3 K) :
    letI := combinatorialChartedSpace K hK
    ∀ (D : FiniteSurfaceMap K.space) (BdM : Set K.space)
      (G : Geometry.SimplicialComplex ℝ E),
      D '' D.domain ∩ BdM = Set.range D.boundary →
      (∀ y ∈ doublePointSet D D.domain,
        ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) K.space, y ∈ e.source ∧
          HasPLNormalDoubleCrossingAt (e ∘ D) (D.domain ∩ D ⁻¹' e.source)
            (e '' (e.source ∩ BdM)) (e y)) →
      G.space = Subtype.val '' doublePointSet D D.domain →
      ∀ s ∈ G.faces, s.card ≤ 2 := by
  let _ := combinatorialChartedSpace K hK
  intro D BdM G himage hcross hspace s hs
  refine card_le_two_of_locally_injOn_into_line (F := EuclideanSpace ℝ (Fin 3)) G
    (fun x hx => ?_) hs
  obtain ⟨g, u, N, hu0, hNopen, hxN, -, hPLg, -, hgerm⟩ :=
    FiniteSurfaceMap.exists_ambient_ray_germ_doublePointSet K hK D BdM himage hcross x
      (hspace ▸ hx)
  refine ⟨g, ℝ ∙ u, N ∩ K.space, finrank_span_singleton hu0, ?_, hPLg.isPiecewiseAffineOn,
    hPLg.bijOn.injOn, ?_⟩
  · refine mem_nhdsWithin.mpr ⟨N, hNopen, hxN, ?_⟩
    rintro z ⟨hzN, hzG⟩
    rw [hspace] at hzG
    obtain ⟨w, -, hwz⟩ := hzG
    exact ⟨hzN, hwz ▸ w.2⟩
  · intro z hz hzG
    rw [hspace] at hzG
    obtain ⟨-, t, -, hteq⟩ := (hgerm z hz.1).mp hzG
    rw [Submodule.mem_span_singleton]
    exact ⟨t, hteq.symm⟩
end Ambient

section Cell
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
open Classical in
theorem FiniteSurfaceMap.exists_local_arc_model_image_doublePointSet
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsCombinatorialManifold 3 K) :
    letI := combinatorialChartedSpace K hK
    ∀ (D : FiniteSurfaceMap K.space) (BdM : Set K.space),
      D '' D.domain ∩ BdM = Set.range D.boundary →
      (∀ y ∈ doublePointSet D D.domain,
        ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) K.space, y ∈ e.source ∧
          HasPLNormalDoubleCrossingAt (e ∘ D) (D.domain ∩ D ⁻¹' e.source)
            (e '' (e.source ∩ BdM)) (e y)) →
      ∀ x ∈ Subtype.val '' doublePointSet D D.domain,
        ∃ (H : Geometry.SimplicialComplex ℝ E) (N : Set E),
          H.faces.Finite ∧ IsPLBall 1 H.space ∧ ({x} : Finset E) ∈ H.faces ∧
            IsOpen N ∧ x ∈ N ∧
              (∀ z ∈ N, (z ∈ Subtype.val '' doublePointSet D D.domain ↔ z ∈ H.space)) ∧
                ((boundaryComplex 1 H).space).Finite ∧
                  (x ∈ (boundaryComplex 1 H).space ↔ x ∈ Subtype.val '' BdM) := by
  let _ := combinatorialChartedSpace K hK
  intro D BdM himage hcross x hx
  obtain ⟨g, u, N₀, hu0, hNopen, hxN, hgx, hPLg, hopenimg, hgerm⟩ :=
    FiniteSurfaceMap.exists_ambient_ray_germ_doublePointSet K hK D BdM himage hcross x hx
  obtain ⟨H, N, hHfin, hHball, hxH, hNopen', hxN', -, hgermH, hbdfin, hbdiff⟩ :=
    exists_isPLBall_one_local_model_of_ray_germ (x ∈ Subtype.val '' BdM) hu0 hNopen hxN hgx
      hPLg hopenimg hx hgerm
  exact ⟨H, N, hHfin, hHball, hxH, hNopen', hxN', hgermH, hbdfin, hbdiff⟩
open Classical in
theorem FiniteSurfaceMap.finite_image_doublePointSet_inter_boundary
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsCombinatorialManifold 3 K) :
    letI := combinatorialChartedSpace K hK
    ∀ (D : FiniteSurfaceMap K.space) (BdM : Set K.space),
      (∀ x ∈ D.domain, ∃ V ∈ 𝓝[D.domain] x, Set.InjOn D V) →
      D '' D.domain ∩ BdM = Set.range D.boundary →
      (∀ y ∈ doublePointSet D D.domain,
        ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) K.space, y ∈ e.source ∧
          HasPLNormalDoubleCrossingAt (e ∘ D) (D.domain ∩ D ⁻¹' e.source)
            (e '' (e.source ∩ BdM)) (e y)) →
      (Subtype.val '' doublePointSet D D.domain ∩ Subtype.val '' BdM).Finite := by
  let _ := combinatorialChartedSpace K hK
  intro D BdM hloc himage hcross
  have hcompact : IsCompact (Subtype.val '' doublePointSet D D.domain) :=
    (FiniteSurfaceMap.isCompact_doublePointSet D hloc).image continuous_subtype_val
  exact finite_inter_of_local_arc_models hcompact
    (FiniteSurfaceMap.exists_local_arc_model_image_doublePointSet K hK D BdM himage hcross)
end Cell

section Recognition
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
open Classical in
theorem FiniteSurfaceMap.exists_triangulation_image_doublePointSet
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsCombinatorialManifold 3 K) :
    letI := combinatorialChartedSpace K hK
    ∀ (D : FiniteSurfaceMap K.space) (BdM : Set K.space),
      (∀ x ∈ D.domain, ∃ V ∈ 𝓝[D.domain] x, Set.InjOn D V) →
      D '' D.domain ∩ BdM = Set.range D.boundary →
      (∀ y ∈ doublePointSet D D.domain,
        ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) K.space, y ∈ e.source ∧
          HasPLNormalDoubleCrossingAt (e ∘ D) (D.domain ∩ D ⁻¹' e.source)
            (e '' (e.source ∩ BdM)) (e y)) →
      ∃ G : Geometry.SimplicialComplex ℝ E, G.faces.Finite ∧
        G.space = Subtype.val '' doublePointSet D D.domain ∧
          IsCombinatorialManifoldWithBoundary 1 G ∧
            (boundaryComplex 1 G).space =
              Subtype.val '' doublePointSet D D.domain ∩ Subtype.val '' BdM := by
  let _ := combinatorialChartedSpace K hK
  intro D BdM hloc himage hcross
  have hpoly : IsPolyhedron (Subtype.val '' doublePointSet D D.domain) :=
    FiniteSurfaceMap.isPolyhedron_image_doublePointSet K hK D hloc
  obtain ⟨G₀, hG₀fin, hG₀space⟩ := hpoly.exists_simplicialComplex
  have _ : Finite G₀.faces := hG₀fin.to_subtype
  have hbdfinite : (Subtype.val '' doublePointSet D D.domain ∩ Subtype.val '' BdM).Finite :=
    FiniteSurfaceMap.finite_image_doublePointSet_inter_boundary K hK D BdM hloc himage hcross
  obtain ⟨G, hsubG, hGfin, hGvert⟩ :=
    exists_isSubdivision_singleton_mem_of_finset G₀ hbdfinite.toFinset (by
      rw [hbdfinite.coe_toFinset, hG₀space]
      exact inter_subset_left)
  have _ : Finite G.faces := hGfin.to_subtype
  have hGspace : G.space = Subtype.val '' doublePointSet D D.domain := by
    rw [hsubG.space_eq, hG₀space]
  have hGcard : ∀ s ∈ G.faces, s.card ≤ 2 :=
    FiniteSurfaceMap.card_le_two_of_space_eq_image_doublePointSet K hK D BdM G himage hcross
      hGspace
  have hmodel :=
    FiniteSurfaceMap.exists_local_arc_model_image_doublePointSet K hK D BdM himage hcross
  have hev : ∀ x ∈ Subtype.val '' doublePointSet D D.domain,
      ∀ (H : Geometry.SimplicialComplex ℝ E) (N : Set E), IsOpen N → x ∈ N →
        (∀ z ∈ N, (z ∈ Subtype.val '' doublePointSet D D.domain ↔ z ∈ H.space)) →
          ∀ᶠ z in 𝓝 x, (z ∈ G.space ↔ z ∈ H.space) := by
    intro x _ H N hNopen hxN hgerm
    filter_upwards [hNopen.mem_nhds hxN] with z hz
    rw [hGspace]
    exact hgerm z hz
  have hGman : IsCombinatorialManifoldWithBoundary 1 G := by
    refine isCombinatorialManifoldWithBoundary_one_of_locally_eq G hGcard fun x hx => ?_
    rw [hGspace] at hx
    obtain ⟨H, N, hHfin, hHball, -, hNopen, hxN, hgerm, -, -⟩ := hmodel x hx
    have _ : Finite H.faces := hHfin.to_subtype
    exact ⟨H, hHfin, IsPLBall.isCombinatorialManifoldWithBoundary (n := 0) hHball,
      (hgerm x hxN).mp hx, hev x hx H N hNopen hxN hgerm⟩
  have hGbd : (boundaryComplex 1 G).space =
      Subtype.val '' doublePointSet D D.domain ∩ Subtype.val '' BdM := by
    ext x
    constructor
    · intro hxb
      have hxS : x ∈ Subtype.val '' doublePointSet D D.domain := by
        rw [← hGspace]
        exact boundaryComplex_space_subset 1 G hxb
      refine ⟨hxS, ?_⟩
      obtain ⟨H, N, hHfin, hHball, hxH, hNopen, hxN, hgerm, -, hbdiff⟩ := hmodel x hxS
      have _ : Finite H.faces := hHfin.to_subtype
      have hxGf : ({x} : Finset E) ∈ G.faces :=
        ((mem_boundaryComplex_one_space_iff G hGcard).mp hxb).1
      exact hbdiff.mp ((mem_boundaryComplex_one_space_iff_of_eventually_eq G H hGcard
        (IsPLBall.isCombinatorialManifoldWithBoundary (n := 0) hHball) hxGf hxH
        (hev x hxS H N hNopen hxN hgerm)).mp hxb)
    · rintro ⟨hxS, hxB⟩
      obtain ⟨H, N, hHfin, hHball, hxH, hNopen, hxN, hgerm, -, hbdiff⟩ := hmodel x hxS
      have _ : Finite H.faces := hHfin.to_subtype
      have hxGf : ({x} : Finset E) ∈ G.faces :=
        hGvert x (hbdfinite.mem_toFinset.mpr ⟨hxS, hxB⟩)
      exact (mem_boundaryComplex_one_space_iff_of_eventually_eq G H hGcard
        (IsPLBall.isCombinatorialManifoldWithBoundary (n := 0) hHball) hxGf hxH
        (hev x hxS H N hNopen hxN hgerm)).mpr (hbdiff.mpr hxB)
  exact ⟨G, hGfin, hGspace, hGman, hGbd⟩
end Recognition

end RauzyN4.AnnularNormalization
