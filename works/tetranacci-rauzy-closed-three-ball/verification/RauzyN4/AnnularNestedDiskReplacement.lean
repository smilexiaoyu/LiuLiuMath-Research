import RauzyN4.FiniteSurfaceMap
import RauzyN4.AnnulusBandSpliceBranches

/-!
Actual nested-disk replacement on a finite planar surface.  The source
may be an annulus.  An actual clean inner disk is substituted for the
actual enclosing disk.  The map is constructed internally, all boundary
values are fixed, properness is pointwise, and the surviving double set
is clopen in the old double set.  In particular finite branch descent is
available without inferring a count from strict point-set inclusion.
-/
noncomputable section
open Set Topology Classical Filter
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularNestedDiskReplacement

open AnnularNormalization

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

universe u
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem doublePointSet_eq_image_of_injective_pullback
    {X Y : Type*} {P : Set X} {f g : X → Y} {pullback : X → X}
    (hinj : InjOn pullback P) (heq : EqOn (f ∘ pullback) g P) :
    doublePointSet g P = doublePointSet f (pullback '' P) := by
  apply Subset.antisymm
  · rintro y ⟨x, hx, z, hz, hxz, hGx, hGz⟩
    exact ⟨pullback x, ⟨x, hx, rfl⟩, pullback z, ⟨z, hz, rfl⟩,
      fun h => hxz (hinj hx hz h), (heq hx).trans hGx, (heq hz).trans hGz⟩
  · rintro y ⟨_, ⟨x, hx, rfl⟩, _, ⟨z, hz, rfl⟩, hxz, hDx, hDz⟩
    exact ⟨x, hx, z, hz, fun h => hxz (congrArg pullback h),
      (heq hx).symm.trans hDx, (heq hz).symm.trans hDz⟩

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M]

/-- A map-producing surgery on the literal same source.  The two disk
witnesses are actual subsets, and all new regularity, fibers, normal
charts and branch-set topology are proved for the resulting map. -/
theorem exists_nested_disk_replacement
    (D : FiniteSurfaceMap M) {BdM Γ : Set M}
    (hloc : ∀ x ∈ D.domain, ∃ U ∈ 𝓝[D.domain] x, InjOn (⇑D) U)
    (hfiber : ∀ y, (D.domain ∩ (⇑D) ⁻¹' {y}).encard ≤ 2)
    (hproper : D.domain ∩ (⇑D) ⁻¹' BdM = frontier D.domain)
    (hnormal : ∀ y ∈ doublePointSet (⇑D) D.domain,
      ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
        HasPLNormalDoubleCrossingAt (⇑e ∘ ⇑D) (D.domain ∩ (⇑D) ⁻¹' e.source)
          (⇑e '' (e.source ∩ BdM)) (e y))
    (hΓclosed : IsClosed Γ) (hΓdouble : Γ ⊆ doublePointSet (⇑D) D.domain)
    {J T Q E : Set Plane} {k : Plane → Plane}
    (hJT : Disjoint J T) (hpre : D.domain ∩ (⇑D) ⁻¹' Γ = J ∪ T)
    (hQ : IsPLBall 2 Q) (hfrontQ : frontier Q = J)
    (hclean : doublePointPreimage (⇑D) D.domain ∩ Q = J) (hinj : InjOn (⇑D) Q)
    (hE : IsPLBall 2 E) (hEint : E ⊆ interior D.domain) (hfrontE : frontier E = T)
    (hk : IsPLHomeomorphOn k E Q) (hkT : k '' T = J)
    (hkcompat : EqOn (⇑D) (⇑D ∘ k) T) (hnested : Q ⊆ interior E) :
    ∃ G : FiniteSurfaceMap M,
      G.domain = D.domain ∧ EqOn (⇑G) (⇑D) (D.domain \ E) ∧
      EqOn (⇑G) (⇑D) (frontier D.domain) ∧ (⇑G) '' G.domain ⊆ (⇑D) '' D.domain ∧
      G.domain ∩ (⇑G) ⁻¹' BdM = frontier G.domain ∧
      (∀ x ∈ G.domain, ∃ U ∈ 𝓝[G.domain] x, InjOn (⇑G) U) ∧
      (∀ y, (G.domain ∩ (⇑G) ⁻¹' {y}).encard ≤ 2) ∧
      doublePointSet (⇑G) G.domain = doublePointSet (⇑D) ((D.domain \ E) ∪ Q) ∧
      doublePointSet (⇑G) G.domain ⊆ doublePointSet (⇑D) D.domain ∧
      Disjoint (doublePointSet (⇑G) G.domain) Γ ∧
      (∀ y ∈ doublePointSet (⇑G) G.domain,
        ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
          HasPLNormalDoubleCrossingAt (⇑e ∘ ⇑G) (G.domain ∩ (⇑G) ⁻¹' e.source)
            (⇑e '' (e.source ∩ BdM)) (e y)) ∧
      IsClopen (((↑) : doublePointSet (⇑D) D.domain → M) ⁻¹'
        doublePointSet (⇑G) G.domain) := by
  classical
  have hDclosed : IsClosed D.domain := D.domainData.isPolyhedron.isCompact.isClosed
  have hQclosed : IsClosed Q := hQ.isPolyhedron.isCompact.isClosed
  have hEclosed : IsClosed E := hE.isPolyhedron.isCompact.isClosed
  have hQE : Q ⊆ E := hnested.trans interior_subset
  have hTE : T ⊆ E := by
    rw [← hfrontE]
    exact hEclosed.frontier_subset
  have hTpre : T ⊆ (D.domain ∩ (⇑D) ⁻¹' Γ) := by
    rw [hpre]
    exact subset_union_right
  have hJpre : J ⊆ (D.domain ∩ (⇑D) ⁻¹' Γ) := by
    rw [hpre]
    exact subset_union_left
  have hED : E ⊆ D.domain := hEint.trans interior_subset
  have hQD : Q ⊆ D.domain := hQE.trans hED
  have hpreDouble : D.domain ∩ (⇑D) ⁻¹' Γ ⊆ doublePointPreimage (⇑D) D.domain :=
    fun x hx => ⟨hx.1, hΓdouble hx.2⟩
  have hTQ : Disjoint T Q :=
    Set.disjoint_left.mpr fun x hxT hxQ =>
      Set.disjoint_left.mp hJT (hclean.subset ⟨hpreDouble (hTpre hxT), hxQ⟩) hxT
  have hJQ : J ⊆ Q := by
    rw [← hfrontQ]
    exact hQclosed.frontier_subset
  have hkmaps : MapsTo k E Q := hk.bijOn.mapsTo
  have hkinj : InjOn k E := hk.bijOn.injOn
  obtain ⟨r, hrE, hrout⟩ : ∃ r : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      (∀ x ∈ E, r x = k x) ∧ (∀ x, x ∉ E → r x = x) :=
    ⟨E.piecewise k id, fun x hx => Set.piecewise_eq_of_mem _ _ _ hx,
      fun x hx => Set.piecewise_eq_of_notMem _ _ _ hx⟩
  obtain ⟨G, hGdom, hGr⟩ : ∃ G : FiniteSurfaceMap M, G.domain = D.domain ∧
      ∀ x, ⇑G x = ⇑D (r x) := by
    have hseam : E ∩ (D.domain \ interior E) = T := by
      rw [← hfrontE, hEclosed.frontier_eq]
      exact Subset.antisymm (fun x hx => ⟨hx.1, hx.2.2⟩) fun x hx => ⟨hx.1, hED hx.1, hx.2⟩
    have hcover : E ∪ (D.domain \ interior E) = D.domain := by
      refine Subset.antisymm (union_subset hED Set.sdiff_subset) fun x hx => ?_
      by_cases hxi : x ∈ interior E
      · exact Or.inl (interior_subset hxi)
      · exact Or.inr ⟨hx, hxi⟩
    have h₁ : IsPLOn 2 3 (⇑D ∘ k) E :=
      isPLOn_comp_isPiecewiseAffineOn_of_mapsTo D.isPLOn hk.isPiecewiseAffineOn
        (hkmaps.mono_right hQD)
    have h₂ : IsPLOn 2 3 (⇑D) (D.domain \ interior E) :=
      D.isPLOn.mono_of_isPolyhedron
        (D.domainData.isPolyhedron.sdiff_interior_of_isPLBall hE) Set.sdiff_subset
    have h₃ : EqOn (⇑D ∘ k) (⇑D) (E ∩ (D.domain \ interior E)) := by
      rw [hseam]
      exact fun x hx => (hkcompat hx).symm
    have hPL : IsPLOn 2 3 (E.piecewise (⇑D ∘ k) (⇑D)) D.domain := by
      have h := IsPLOn.piecewise_of_isClosed h₁ h₂ hEclosed (hDclosed.sdiff isOpen_interior) h₃
      rwa [hcover] at h
    refine ⟨⟨D.domain, D.domainData, E.piecewise (⇑D ∘ k) (⇑D), hPL⟩, rfl, fun x => ?_⟩
    by_cases hx : x ∈ E
    · change E.piecewise (⇑D ∘ k) (⇑D) x = ⇑D (r x)
      rw [Set.piecewise_eq_of_mem _ _ _ hx, hrE x hx]
      rfl
    · change E.piecewise (⇑D ∘ k) (⇑D) x = ⇑D (r x)
      rw [Set.piecewise_eq_of_notMem _ _ _ hx, hrout x hx]
  have hGcont : ContinuousOn (⇑G) D.domain := by
    rw [← hGdom]
    exact G.continuousOn
  have hrmaps : MapsTo r D.domain D.domain := by
    intro x hx
    by_cases hxE : x ∈ E
    · rw [hrE x hxE]
      exact hQD (hkmaps hxE)
    · rw [hrout x hxE]
      exact hx
  have hrinj : InjOn r D.domain := by
    intro x hx y hy hxy
    by_cases hxE : x ∈ E <;> by_cases hyE : y ∈ E
    · rw [hrE x hxE, hrE y hyE] at hxy
      exact hkinj hxE hyE hxy
    · rw [hrE x hxE, hrout y hyE] at hxy
      exact absurd (hQE (hxy ▸ hkmaps hxE)) hyE
    · rw [hrout x hxE, hrE y hyE] at hxy
      exact absurd (hQE (hxy ▸ hkmaps hyE)) hxE
    · rwa [hrout x hxE, hrout y hyE] at hxy
  have hrimage : r '' D.domain = (D.domain \ E) ∪ Q := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      by_cases hxE : x ∈ E
      · refine Or.inr ?_
        rw [hrE x hxE]
        exact hkmaps hxE
      · refine Or.inl ?_
        rw [hrout x hxE]
        exact ⟨hx, hxE⟩
    · rintro z (⟨hzD, hzE⟩ | hzQ)
      · exact ⟨z, hzD, hrout z hzE⟩
      · obtain ⟨w, hwE, hwz⟩ := hk.bijOn.surjOn hzQ
        exact ⟨w, hED hwE, (hrE w hwE).trans hwz⟩
  have hPD : (D.domain \ E) ∪ Q ⊆ D.domain := union_subset Set.sdiff_subset hQD
  have hdps : doublePointSet (⇑G) G.domain = doublePointSet (⇑D) ((D.domain \ E) ∪ Q) := by
    rw [doublePointSet_eq_image_of_injective_pullback (f := (⇑D)) (g := (⇑G)) (pullback := r)
      (hGdom ▸ hrinj) (fun x _ => (hGr x).symm), hGdom, hrimage]
  have hdsub : doublePointSet (⇑G) G.domain ⊆ doublePointSet (⇑D) D.domain := by
    rw [hdps]
    rintro z ⟨u, hu, v, hv, huv, huz, hvz⟩
    exact ⟨u, hPD hu, v, hPD hv, huv, huz, hvz⟩
  have hfibreOut : ∀ y ∈ doublePointSet (⇑G) G.domain,
      D.domain ∩ ⇑D ⁻¹' {y} ⊆ D.domain \ E := by
    intro y hy
    rw [hdps] at hy
    obtain ⟨u, hu, v, hv, huv, huy, hvy⟩ := hy
    have hnotQ : ∀ w ∈ (D.domain \ E) ∪ Q, ∀ w' ∈ (D.domain \ E) ∪ Q, w ≠ w' →
        ⇑D w = y → ⇑D w' = y → w ∉ Q := by
      intro w hw w' hw' hww' hwy hw'y hwQ
      have hwJ : w ∈ J :=
        hclean.subset
          ⟨⟨hPD hw, ⟨w, hPD hw, w', hPD hw', hww', rfl, hw'y.trans hwy.symm⟩⟩, hwQ⟩
      have hwcar : ⇑D w ∈ Γ := (hJpre hwJ).2
      have hw'car : ⇑D w' ∈ Γ := by
        rw [hw'y, ← hwy]
        exact hwcar
      have hw'pre : w' ∈ (D.domain ∩ (⇑D) ⁻¹' Γ) := ⟨hPD hw', hw'car⟩
      rw [hpre] at hw'pre
      rcases hw'pre with hw'J | hw'T
      · exact hww' (hinj hwQ (hJQ hw'J) (hwy.trans hw'y.symm))
      · rcases hw' with ⟨-, hw'E⟩ | hw'Q
        · exact hw'E (hTE hw'T)
        · exact Set.disjoint_left.mp hTQ hw'T hw'Q
    have huD : u ∈ D.domain \ E := hu.resolve_right (hnotQ u hu v hv huv huy hvy)
    have hvD : v ∈ D.domain \ E := hv.resolve_right (hnotQ v hv u hu (Ne.symm huv) hvy huy)
    have hfib : D.domain ∩ ⇑D ⁻¹' {y} = {u, v} :=
      fiber_eq_pair_of_encard_le_two (⇑D) D.domain huD.1 hvD.1 huv huy hvy (hfiber y)
    rw [hfib]
    rintro w (rfl | rfl)
    · exact huD
    · exact hvD
  have hfibreEq : ∀ y ∈ doublePointSet (⇑G) G.domain,
      ∀ᶠ z in 𝓝 y, D.domain ∩ ⇑D ⁻¹' {z} = D.domain ∩ ⇑G ⁻¹' {z} := by
    intro y hy
    obtain ⟨a, haD, b, hbD, hab, hay, hby⟩ := hdsub hy
    have hfib : D.domain ∩ (⇑D) ⁻¹' {y} = {a, b} :=
      fiber_eq_pair_of_encard_le_two (⇑D) D.domain haD hbD hab hay hby (hfiber y)
    have hsub := hfibreOut y hy
    rw [hfib] at hsub
    have ha : a ∈ D.domain \ E := hsub (Or.inl rfl)
    have hb : b ∈ D.domain \ E := hsub (Or.inr rfl)
    have hnhdsa : D.domain \ E ∈ 𝓝[D.domain] a :=
      Filter.inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (hEclosed.isOpen_compl.mem_nhds ha.2))
    have hnhdsb : D.domain \ E ∈ 𝓝[D.domain] b :=
      Filter.inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (hEclosed.isOpen_compl.mem_nhds hb.2))
    filter_upwards [eventually_preimage_subset_union_of_fiber_eq_pair (⇑D)
      D.domainData.isPolyhedron.isCompact D.continuousOn hfib hnhdsa hnhdsb] with z hz
    have hzout : D.domain ∩ ⇑D ⁻¹' {z} ⊆ D.domain \ E := fun w hw => (hz hw).elim id id
    refine Subset.antisymm (fun w hw => ⟨hw.1, ?_⟩) fun w hw => ⟨hw.1, ?_⟩
    · change ⇑G w = z
      rw [hGr w, hrout w (hzout hw).2]
      exact hw.2
    · have hwE : w ∉ E := by
        intro hwE
        have hkw : k w ∈ D.domain ∩ ⇑D ⁻¹' {z} := by
          refine ⟨hQD (hkmaps hwE), ?_⟩
          have hww : ⇑G w = z := hw.2
          rw [hGr w, hrE w hwE] at hww
          exact hww
        exact (hzout hkw).2 (hQE (hkmaps hwE))
      change ⇑D w = z
      have hww : ⇑G w = z := hw.2
      rwa [hGr w, hrout w hwE] at hww
  have hinjtransfer : ∀ U : Set (EuclideanSpace ℝ (Fin 2)), U ⊆ D.domain → InjOn (⇑D) U →
      InjOn (⇑G) U := by
    intro U hUD hU
    have hmixed : ∀ x ∈ U, ∀ y ∈ U, x ∉ E → y ∈ E → ⇑G x ≠ ⇑G y := by
      intro x hx y hy hxE hyE hxy
      rw [hGr x, hrout x hxE, hGr y, hrE y hyE] at hxy
      have hne : x ≠ k y := fun h => hxE (hQE (h ▸ hkmaps hyE))
      have hky : k y ∈ J :=
        hclean.subset ⟨⟨hQD (hkmaps hyE),
          ⟨x, hUD hx, k y, hQD (hkmaps hyE), hne, hxy, rfl⟩⟩, hkmaps hyE⟩
      obtain ⟨t, htT, htk⟩ : ∃ t ∈ T, k t = k y := by
        rw [← hkT] at hky
        exact hky
      have hyT : y ∈ T := (hkinj (hTE htT) hyE htk) ▸ htT
      exact hxE (hTE ((hU hx hy (hxy.trans (hkcompat hyT).symm)) ▸ hyT))
    intro x hx y hy hxy
    by_cases hxE : x ∈ E <;> by_cases hyE : y ∈ E
    · rw [hGr x, hrE x hxE, hGr y, hrE y hyE] at hxy
      exact hkinj hxE hyE (hinj (hkmaps hxE) (hkmaps hyE) hxy)
    · exact absurd hxy.symm (hmixed y hy x hx hyE hxE)
    · exact absurd hxy (hmixed x hx y hy hxE hyE)
    · rw [hGr x, hrout x hxE, hGr y, hrout y hyE] at hxy
      exact hU hx hy hxy
  have hloc : ∀ x ∈ G.domain, ∃ W ∈ 𝓝[G.domain] x, InjOn (⇑G) W := by
    rw [hGdom]
    intro x hx
    obtain ⟨U, hU, hUinj⟩ := hloc x hx
    exact ⟨U ∩ D.domain, Filter.inter_mem hU self_mem_nhdsWithin,
      hinjtransfer _ inter_subset_right (hUinj.mono inter_subset_left)⟩
  have hfibre : ∀ y : M, (G.domain ∩ ⇑G ⁻¹' {y}).encard ≤ 2 := by
    simp only [hGdom]
    intro y
    have himg : r '' (D.domain ∩ ⇑G ⁻¹' {y}) ⊆ D.domain ∩ ⇑D ⁻¹' {y} := by
      rintro _ ⟨x, ⟨hxD, hxy⟩, rfl⟩
      refine ⟨hrmaps hxD, ?_⟩
      change ⇑D (r x) = y
      rw [← hGr x]
      exact hxy
    calc (D.domain ∩ ⇑G ⁻¹' {y}).encard
        = (r '' (D.domain ∩ ⇑G ⁻¹' {y})).encard :=
          (Set.InjOn.encard_image (hrinj.mono inter_subset_left)).symm
      _ ≤ (D.domain ∩ ⇑D ⁻¹' {y}).encard := Set.encard_mono himg
      _ ≤ 2 := hfiber y
  have hfrontsub : frontier D.domain ⊆ D.domain \ E := by
    intro x hx
    have hxD : x ∈ D.domain := D.frontier_subset_domain hx
    exact ⟨hxD, fun hxE => (mem_interior_iff_notMem_frontier hxD).mp (hEint hxE) hx⟩
  have hoff : EqOn (⇑G) (⇑D) (D.domain \ E) := fun x hx => by
    rw [hGr x, hrout x hx.2]
  have hrangeim : ∀ H : FiniteSurfaceMap M, Set.range H.boundary = ⇑H '' frontier H.domain := by
    intro H
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨x, x.property, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have hrange : Set.range G.boundary = Set.range D.boundary := by
    rw [hrangeim G, hrangeim D, hGdom]
    exact Set.image_congr fun x hx => hoff (hfrontsub hx)
  have himage : ⇑G '' G.domain ⊆ ⇑D '' D.domain := by
    rw [hGdom]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨r x, hrmaps hx, (hGr x).symm⟩
  have hmiss : Disjoint (doublePointSet (⇑G) G.domain) (Γ) := by
    refine Set.disjoint_left.mpr fun y hy hycar => ?_
    obtain ⟨u, hu, -, -, -, huy, -⟩ := hdsub hy
    have hucar : ⇑D u ∈ Γ := by
      rw [huy]
      exact hycar
    have hupre : u ∈ (D.domain ∩ (⇑D) ⁻¹' Γ) := ⟨hu, hucar⟩
    rw [hpre] at hupre
    exact (hfibreOut y hy ⟨hu, huy⟩).2
      (hupre.elim (fun h => hQE (hJQ h)) fun h => hTE h)
  have hcross : ∀ y ∈ doublePointSet (⇑G) G.domain,
      ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
        HasPLNormalDoubleCrossingAt (⇑e ∘ ⇑G) (G.domain ∩ ⇑G ⁻¹' e.source)
          (⇑e '' (e.source ∩ BdM)) (e y) := by
    intro y hy
    obtain ⟨e, he, hye, hcr⟩ := hnormal y (hdsub hy)
    refine ⟨e, he, hye, ?_⟩
    rw [hGdom]
    exact HasPLNormalDoubleCrossingAt.of_eventually_eq_fiber
      (e.continuousOn.comp (hGcont.mono inter_subset_left) fun _ hx => hx.2)
      (eventually_eq_inter_fiber_comp_openPartialHomeomorph e D.domain hye (hfibreEq y hy)) hcr
  have hcompact : IsCompact (doublePointSet (⇑G) G.domain) :=
    isCompact_doublePointSet_of_isLocallyInjective
      G.domainData.isPolyhedron.isCompact G.continuousOn
      (Covering.isLocallyInjective_domRestrict_iff.mpr hloc)
  have hopenin : ∀ y ∈ doublePointSet (⇑G) G.domain,
      doublePointSet (⇑G) G.domain ∈ 𝓝[doublePointSet (⇑D) D.domain] y := by
    rw [hGdom]
    refine doublePointSet_mem_nhdsWithin_of_pullback (O := (D.domain \ E) ∪ Q)
      (S := Γ) D.domainData.isPolyhedron.isCompact
      D.continuousOn hfiber hrmaps (fun x _ => (hGr x).symm) hrinj ?_ ?_ ?_
      hΓclosed (hGdom ▸ hmiss)
    · intro x hx
      rw [← hrimage]
      exact ⟨x, hx, rfl⟩
    · rintro x (⟨hxD, hxE⟩ | hxQ) hxcar
      · exact Filter.mem_of_superset
          (Filter.inter_mem self_mem_nhdsWithin
            (mem_nhdsWithin_of_mem_nhds (hEclosed.isOpen_compl.mem_nhds hxE)))
          Set.subset_union_left
      · have hxint : x ∈ interior Q := by
          refine (mem_interior_iff_notMem_frontier hxQ).mpr ?_
          rw [hfrontQ]
          exact fun hxJ => hxcar (hJpre hxJ).2
        exact Filter.mem_of_superset
          (mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds hxint))
          (interior_subset.trans Set.subset_union_right)
    · intro x hx _
      rw [← hrimage] at hx
      exact hx
  have hproperG : G.domain ∩ (⇑G) ⁻¹' BdM = frontier G.domain := by
    rw [hGdom]
    apply Subset.antisymm
    · rintro x ⟨hxD, hxB⟩
      have hrxB : D (r x) ∈ BdM := by
        rw [← hGr x]
        exact hxB
      have hrxfront : r x ∈ frontier D.domain := hproper.subset ⟨hrmaps hxD, hrxB⟩
      by_cases hxE : x ∈ E
      · have hrxint : r x ∈ interior D.domain := by
          rw [hrE x hxE]
          exact hEint (hQE (hkmaps hxE))
        exact ((mem_interior_iff_notMem_frontier (hrmaps hxD)).mp hrxint hrxfront).elim
      · rwa [hrout x hxE] at hrxfront
    · intro x hxfront
      have hxD := D.frontier_subset_domain hxfront
      refine ⟨hxD, ?_⟩
      change G x ∈ BdM
      rw [hoff (hfrontsub hxfront)]
      exact (hproper.superset hxfront).2
  have hfixed : EqOn (⇑G) (⇑D) (frontier D.domain) :=
    fun x hx => hoff (hfrontsub hx)
  have hclopen : IsClopen (((↑) : doublePointSet (⇑D) D.domain → M) ⁻¹'
      doublePointSet (⇑G) G.domain) := by
    refine ⟨hcompact.isClosed.preimage continuous_subtype_val, ?_⟩
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    exact preimage_coe_mem_nhds_subtype.mpr (hopenin y hy)
  exact ⟨G, hGdom, hoff, hfixed, himage, hproperG,
    hloc, hfibre, hdps, hdsub, hmiss, hcross, hclopen⟩

/-- The actual nested replacement removes a whole old branch.  Its
clopen surviving set is exactly a strictly smaller subfamily of the
original finite connected branches. -/
theorem strict_branch_subfamily_of_nested_replacement
    {D G : FiniteSurfaceMap M} {ι : Type*} [Fintype ι]
    (B : ι → Set M) (hcover : doublePointSet (⇑D) D.domain = ⋃ i, B i)
    (hconnected : ∀ i, IsConnected (B i))
    (hsub : doublePointSet (⇑G) G.domain ⊆ doublePointSet (⇑D) D.domain)
    (hclopen : IsClopen (((↑) : doublePointSet (⇑D) D.domain → M) ⁻¹'
      doublePointSet (⇑G) G.domain))
    (c : ι) (hmiss : Disjoint (doublePointSet (⇑G) G.domain) (B c)) :
    ∃ J : Finset ι, c ∉ J ∧ J.card < Fintype.card ι ∧
      doublePointSet (⇑G) G.domain = ⋃ i ∈ J, B i :=
  AnnulusBandSplice.exists_strict_branch_subfamily B hcover hconnected hsub hclopen c hmiss

end RauzyN4.AnnularNestedDiskReplacement
