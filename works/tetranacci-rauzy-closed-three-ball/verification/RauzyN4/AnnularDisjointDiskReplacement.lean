import RauzyN4.AnnularDisjointCleanCap
import RauzyN4.AnnulusBandSpliceBranches

/-!
Actual disjoint-disk surgery on the same finite surface.  The clean cap
is constructed internally.  Its pasting retains all source boundary
values, properness, local injectivity, the two-point fiber bound and the
original normal charts at every surviving double point.  The surviving
double set is clopen in the original double set, and consequently is an
actual strictly smaller subfamily of the original finite branches.

The pasting argument is adapted from paid PinnedVendorUnit379
(DifferentialGeometry contributors, Apache 2.0).
-/
noncomputable section
open Set Topology Classical Filter
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularDisjointDiskReplacement
open AnnularNormalization
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

universe u
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M]

/-- A conclusion certificate for the map produced below.  Every field
refers to the literal source and target maps. -/
structure IsDisjointDiskReplacement (D G : FiniteSurfaceMap M)
    (BdM Γ V : Set M) (Q E E' : Set Plane) : Prop where
  enlarged_disk : IsPLBall 2 E'
  old_disk_inside : E ⊆ interior E'
  support_inside : E' ⊆ interior D.domain
  clean_disk_disjoint : Disjoint Q E'
  same_domain : G.domain = D.domain
  fixed_outside : EqOn (⇑G) (⇑D) (D.domain \ E')
  fixed_frontier : EqOn (⇑G) (⇑D) (frontier D.domain)
  image_control : (⇑G) '' G.domain ⊆ (⇑D) '' D.domain ∪ V
  proper : G.domain ∩ (⇑G) ⁻¹' BdM = frontier G.domain
  locallyInjective : ∀ x ∈ G.domain, ∃ U ∈ 𝓝[G.domain] x, InjOn (⇑G) U
  fiber_le_two : ∀ y, (G.domain ∩ (⇑G) ⁻¹' {y}).encard ≤ 2
  doublePointSet_eq : doublePointSet (⇑G) G.domain =
    doublePointSet (⇑D) (D.domain \ interior E')
  doublePointSet_subset : doublePointSet (⇑G) G.domain ⊆ doublePointSet (⇑D) D.domain
  branch_deleted : Disjoint (doublePointSet (⇑G) G.domain) Γ
  normal : ∀ y ∈ doublePointSet (⇑G) G.domain,
    ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
      HasPLNormalDoubleCrossingAt (⇑e ∘ ⇑G) (G.domain ∩ (⇑G) ⁻¹' e.source)
        (⇑e '' (e.source ∩ BdM)) (e y)
  surviving_clopen : IsClopen (((↑) : doublePointSet (⇑D) D.domain → M) ⁻¹'
    doublePointSet (⇑G) G.domain)

/-- Isolation of an actual target branch gives the closed source
remainder used by the collar producer. -/
theorem closed_source_double_remainder (D : FiniteSurfaceMap M)
    {Γ : Set M} {J T : Set Plane}
    (hpre : D.domain ∩ (⇑D) ⁻¹' Γ = J ∪ T)
    (hrest : IsClosed (doublePointSet (⇑D) D.domain \ Γ)) :
    IsClosed (doublePointPreimage (⇑D) D.domain \ (J ∪ T)) := by
  letI : CompactSpace D.domain :=
    isCompact_iff_compactSpace.mp D.domainData.isPolyhedron.isCompact
  let F : C(D.domain, M) :=
    ⟨fun x => D x, continuousOn_iff_continuous_domRestrict.mp D.continuousOn⟩
  have hc : IsCompact (F ⁻¹' (doublePointSet (⇑D) D.domain \ Γ)) :=
    (hrest.preimage F.continuous).isCompact
  have himage : ((↑) : D.domain → Plane) ''
      (F ⁻¹' (doublePointSet (⇑D) D.domain \ Γ)) =
        doublePointPreimage (⇑D) D.domain \ (J ∪ T) := by
    apply Subset.antisymm
    · rintro x ⟨z, hz, rfl⟩
      change D z ∈ doublePointSet (⇑D) D.domain \ Γ at hz
      exact ⟨⟨z.property, hz.1⟩, fun hzJT => hz.2 (hpre.symm.subset hzJT).2⟩
    · rintro x ⟨⟨hxD, hxdouble⟩, hxJT⟩
      refine ⟨⟨x, hxD⟩, ?_, rfl⟩
      change D x ∈ doublePointSet (⇑D) D.domain \ Γ
      exact ⟨hxdouble, fun hxΓ => hxJT (hpre.subset ⟨hxD, hxΓ⟩)⟩
  rw [← himage]
  exact (hc.image continuous_subtype_val).isClosed

variable [HasGroupoid M (plGroupoid 3)]

/-- The full actual disjoint-disk replacement.  No new cap, normal map,
branch count or ambient isotopy is assumed. -/
theorem exists_disjoint_disk_replacement
    (D : FiniteSurfaceMap M) {BdM Γ : Set M}
    (hloc : ∀ x ∈ D.domain, ∃ U ∈ 𝓝[D.domain] x, InjOn (⇑D) U)
    (hfiber : ∀ y, (D.domain ∩ (⇑D) ⁻¹' {y}).encard ≤ 2)
    (hproper : D.domain ∩ (⇑D) ⁻¹' BdM = frontier D.domain)
    (hnormal : ∀ y ∈ doublePointSet (⇑D) D.domain,
      ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
        HasPLNormalDoubleCrossingAt (⇑e ∘ ⇑D) (D.domain ∩ (⇑D) ⁻¹' e.source)
          (⇑e '' (e.source ∩ BdM)) (e y))
    (hΓdouble : Γ ⊆ doublePointSet (⇑D) D.domain)
    {J T Q E : Set Plane} {k : Plane → Plane}
    (hJ : IsPLSphere 1 J) (hT : IsPLSphere 1 T) (hJT : Disjoint J T)
    (hpre : D.domain ∩ (⇑D) ⁻¹' Γ = J ∪ T)
    (hrestclosed : IsClosed (doublePointPreimage (⇑D) D.domain \ (J ∪ T)))
    (hQ : IsPLBall 2 Q) (hQsub : Q ⊆ interior D.domain) (hfrontQ : frontier Q = J)
    (hclean : doublePointPreimage (⇑D) D.domain ∩ Q = J) (hinj : InjOn (⇑D) Q)
    (hE : IsPLBall 2 E) (hEint : E ⊆ interior D.domain) (hfrontE : frontier E = T)
    (hk : IsPLHomeomorphOn k E Q) (hkT : k '' T = J)
    (hkcompat : EqOn (⇑D) (⇑D ∘ k) T) (hdisjoint : Disjoint Q E)
    {V : Set M} (hV : IsOpen V) (hQV : (⇑D) '' Q ⊆ V) (hVBd : Disjoint V BdM) :
    ∃ (E' : Set Plane) (G : FiniteSurfaceMap M),
      IsDisjointDiskReplacement D G BdM Γ V Q E E' := by
  classical
  obtain ⟨E', Δ, hE', hEE', hE'int, hQE', hE'clean, hΔdom, hΔinj, hΔV, hΔbd, hΔmeet⟩ :=
    AnnularDisjointCleanCap.exists_adapted_clean_cap D hfiber hnormal hΓdouble
      hJ hT hJT hpre hrestclosed hQ hQsub hfrontQ hclean hinj hE hEint hfrontE
      hk hkT hkcompat hdisjoint hV hQV hVBd
  have hDclosed : IsClosed D.domain := D.domainData.isPolyhedron.isCompact.isClosed
  have hQclosed : IsClosed Q := hQ.isPolyhedron.isCompact.isClosed
  have hEclosed : IsClosed E := hE.isPolyhedron.isCompact.isClosed
  have hE'closed : IsClosed E' := hE'.isPolyhedron.isCompact.isClosed
  have hE'D : E' ⊆ D.domain := hE'int.trans interior_subset
  have hJQ : J ⊆ Q := by
    rw [← hfrontQ]
    exact hQclosed.frontier_subset
  have hTint : T ⊆ interior E' := by
    rw [← hfrontE]
    exact hEclosed.frontier_subset.trans hEE'
  have hfrontE' : ∀ x ∈ E', x ∉ interior E' → x ∈ frontier E' := by
    intro x hx hxi
    rw [hE'closed.frontier_eq]
    exact ⟨hx, hxi⟩
  have hfront : Disjoint (frontier E') (doublePointPreimage (⇑D) D.domain) := by
    refine Set.disjoint_left.mpr fun x hx hxd => ?_
    have hmem : x ∈ (E' \ E) ∩ doublePointPreimage (⇑D) D.domain :=
      ⟨⟨hE'closed.frontier_subset hx, fun hxE => hx.2 (hEE' hxE)⟩, hxd⟩
    rw [hE'clean] at hmem
    exact hmem
  have hOpoly : IsPolyhedron (D.domain \ interior E') :=
    D.domainData.isPolyhedron.sdiff_interior_of_isPLBall hE'
  have hOclosed : IsClosed (D.domain \ interior E') := hDclosed.sdiff isOpen_interior
  have hseam : E' ∩ (D.domain \ interior E') = frontier E' := by
    refine Subset.antisymm (fun x hx => hfrontE' x hx.1 hx.2.2) fun x hx => ?_
    have hxE' : x ∈ E' := hE'closed.frontier_subset hx
    exact ⟨hxE', hE'D hxE', hx.2⟩
  have hcover : E' ∪ (D.domain \ interior E') = D.domain := by
    refine Subset.antisymm (union_subset hE'D Set.sdiff_subset) fun x hx => ?_
    by_cases hxi : x ∈ interior E'
    · exact Or.inl (interior_subset hxi)
    · exact Or.inr ⟨hx, hxi⟩
  have hΔPL : IsPLOn 2 3 (⇑Δ) E' := by
    rw [← hΔdom]
    exact Δ.isPLOn
  have hΔcont : ContinuousOn (⇑Δ) E' := by
    rw [← hΔdom]
    exact Δ.continuousOn
  have hDPL : IsPLOn 2 3 (⇑D) (D.domain \ interior E') :=
    D.isPLOn.mono_of_isPolyhedron hOpoly Set.sdiff_subset
  have hagree : EqOn (⇑Δ) (⇑D) (E' ∩ (D.domain \ interior E')) := by
    rw [hseam]
    exact hΔbd
  have hPL : IsPLOn 2 3 (E'.piecewise (⇑Δ) (⇑D)) D.domain := by
    have h := IsPLOn.piecewise_of_isClosed hΔPL hDPL hE'closed hOclosed hagree
    rwa [hcover] at h
  obtain ⟨G, hGdom, hGE', hGout⟩ : ∃ G : FiniteSurfaceMap M, G.domain = D.domain ∧
      (∀ x ∈ E', ⇑G x = ⇑Δ x) ∧ ∀ x, x ∉ E' → ⇑G x = ⇑D x :=
    ⟨⟨D.domain, D.domainData, E'.piecewise (⇑Δ) (⇑D), hPL⟩, rfl,
      fun x hx => Set.piecewise_eq_of_mem _ _ _ hx,
      fun x hx => Set.piecewise_eq_of_notMem _ _ _ hx⟩
  have hGO : ∀ x ∈ D.domain \ interior E', ⇑G x = ⇑D x := by
    intro x hx
    by_cases hxE' : x ∈ E'
    · rw [hGE' x hxE']
      exact hΔbd (hfrontE' x hxE' hx.2)
    · exact hGout x hxE'
  have hGcont : ContinuousOn (⇑G) D.domain := by
    rw [← hGdom]
    exact G.continuousOn
  have hmix : ∀ x ∈ interior E', ∀ y ∈ D.domain, ⇑Δ x ≠ ⇑D y := by
    intro x hx y hy hxy
    have hmem : ⇑Δ x ∈ ⇑Δ '' E' ∩ ⇑D '' D.domain :=
      ⟨⟨x, interior_subset hx, rfl⟩, ⟨y, hy, hxy.symm⟩⟩
    rw [hΔmeet] at hmem
    obtain ⟨z, hz, hzx⟩ := hmem
    have hzx' : z = x :=
      hΔinj (hE'closed.frontier_subset hz) (interior_subset hx) ((hΔbd hz).trans hzx)
    exact hz.2 (hzx' ▸ hx)
  have hdps : doublePointSet (⇑G) G.domain = doublePointSet (⇑D) (D.domain \ interior E') := by
    ext y
    constructor
    · rintro ⟨u, hu, v, hv, huv, huy, hvy⟩
      rw [hGdom] at hu hv
      by_cases hui : u ∈ interior E' <;> by_cases hvi : v ∈ interior E'
      · exact absurd (hΔinj (interior_subset hui) (interior_subset hvi)
          ((hGE' u (interior_subset hui)).symm.trans
            (huy.trans (hvy.symm.trans (hGE' v (interior_subset hvi)))))) huv
      · exact absurd ((hGE' u (interior_subset hui)).symm.trans
          (huy.trans (hvy.symm.trans (hGO v ⟨hv, hvi⟩)))) (hmix u hui v hv)
      · exact absurd ((hGE' v (interior_subset hvi)).symm.trans
          (hvy.trans (huy.symm.trans (hGO u ⟨hu, hui⟩)))) (hmix v hvi u hu)
      · exact ⟨u, ⟨hu, hui⟩, v, ⟨hv, hvi⟩, huv, (hGO u ⟨hu, hui⟩).symm.trans huy,
          (hGO v ⟨hv, hvi⟩).symm.trans hvy⟩
    · rintro ⟨u, hu, v, hv, huv, huy, hvy⟩
      have hu' : u ∈ G.domain := by
        rw [hGdom]
        exact hu.1
      have hv' : v ∈ G.domain := by
        rw [hGdom]
        exact hv.1
      exact ⟨u, hu', v, hv', huv, (hGO u hu).trans huy, (hGO v hv).trans hvy⟩
  have hdsub : doublePointSet (⇑G) G.domain ⊆ doublePointSet (⇑D) D.domain := by
    rw [hdps]
    rintro z ⟨u, hu, v, hv, huv, huz, hvz⟩
    exact ⟨u, hu.1, v, hv.1, huv, huz, hvz⟩
  have hdoubleOut : ∀ u ∈ D.domain \ interior E', ∀ v ∈ D.domain \ interior E', u ≠ v →
      ⇑D u = ⇑D v → u ∉ E' := by
    intro u hu v hv huv huv' huE'
    exact Set.disjoint_left.mp hfront (hfrontE' u huE' hu.2)
      ⟨hu.1, u, hu.1, v, hv.1, huv, rfl, huv'.symm⟩
  have hfibreOut : ∀ y ∈ doublePointSet (⇑G) G.domain,
      D.domain ∩ ⇑D ⁻¹' {y} ⊆ D.domain \ E' := by
    intro y hy
    rw [hdps] at hy
    obtain ⟨u, hu, v, hv, huv, huy, hvy⟩ := hy
    have hfib := fiber_eq_pair_of_encard_le_two (⇑D) D.domain hu.1 hv.1 huv huy hvy
      (hfiber y)
    rw [hfib]
    rintro w (rfl | rfl)
    · exact ⟨hu.1, hdoubleOut w hu v hv huv (huy.trans hvy.symm)⟩
    · exact ⟨hv.1, hdoubleOut w hv u hu (Ne.symm huv) (hvy.trans huy.symm)⟩
  have hΔnot : ∀ y ∈ doublePointSet (⇑G) G.domain, y ∉ ⇑Δ '' E' := by
    intro y hy hyΔ
    have hyD : y ∈ ⇑D '' D.domain := by
      have hy' := hy
      rw [hdps] at hy'
      obtain ⟨u, hu, -, -, -, huy, -⟩ := hy'
      exact ⟨u, hu.1, huy⟩
    have hmem : y ∈ ⇑Δ '' E' ∩ ⇑D '' D.domain := ⟨hyΔ, hyD⟩
    rw [hΔmeet] at hmem
    obtain ⟨z, hz, hzy⟩ := hmem
    have hzE' : z ∈ E' := hE'closed.frontier_subset hz
    exact (hfibreOut y hy ⟨hE'D hzE', hzy⟩).2 hzE'
  have hΔclosed : IsClosed (⇑Δ '' E') :=
    (hE'.isPolyhedron.isCompact.image_of_continuousOn hΔcont).isClosed
  have hfibreEq : ∀ y ∈ doublePointSet (⇑G) G.domain,
      ∀ᶠ z in 𝓝 y, D.domain ∩ ⇑D ⁻¹' {z} = D.domain ∩ ⇑G ⁻¹' {z} := by
    intro y hy
    obtain ⟨a, haD, b, hbD, hab, hay, hby⟩ := hdsub hy
    have hfib : D.domain ∩ (⇑D) ⁻¹' {y} = {a, b} :=
      fiber_eq_pair_of_encard_le_two (⇑D) D.domain haD hbD hab hay hby (hfiber y)
    have hsub := hfibreOut y hy
    rw [hfib] at hsub
    have ha : a ∈ D.domain \ E' := hsub (Or.inl rfl)
    have hb : b ∈ D.domain \ E' := hsub (Or.inr rfl)
    have hnhdsa : D.domain \ E' ∈ 𝓝[D.domain] a :=
      Filter.inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (hE'closed.isOpen_compl.mem_nhds ha.2))
    have hnhdsb : D.domain \ E' ∈ 𝓝[D.domain] b :=
      Filter.inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (hE'closed.isOpen_compl.mem_nhds hb.2))
    filter_upwards [eventually_preimage_subset_union_of_fiber_eq_pair (⇑D)
      D.domainData.isPolyhedron.isCompact D.continuousOn hfib hnhdsa hnhdsb,
      hΔclosed.isOpen_compl.mem_nhds (hΔnot y hy)] with z hz hzΔ
    have hzout : D.domain ∩ ⇑D ⁻¹' {z} ⊆ D.domain \ E' := fun w hw => (hz hw).elim id id
    refine Subset.antisymm (fun w hw => ⟨hw.1, ?_⟩) fun w hw => ⟨hw.1, ?_⟩
    · change ⇑G w = z
      rw [hGout w (hzout hw).2]
      exact hw.2
    · have hwz : ⇑G w = z := hw.2
      have hwE' : w ∉ E' := fun hwE' => hzΔ ⟨w, hwE', (hGE' w hwE').symm.trans hwz⟩
      change ⇑D w = z
      rw [← hGout w hwE']
      exact hwz
  have hinjtransfer : ∀ U : Set (EuclideanSpace ℝ (Fin 2)), U ⊆ D.domain → InjOn (⇑D) U →
      InjOn (⇑G) U := by
    intro U hUD hU x hx y hy hxy
    by_cases hxi : x ∈ interior E' <;> by_cases hyi : y ∈ interior E'
    · exact hΔinj (interior_subset hxi) (interior_subset hyi)
        ((hGE' x (interior_subset hxi)).symm.trans (hxy.trans (hGE' y (interior_subset hyi))))
    · exact absurd ((hGE' x (interior_subset hxi)).symm.trans
        (hxy.trans (hGO y ⟨hUD hy, hyi⟩))) (hmix x hxi y (hUD hy))
    · exact absurd ((hGE' y (interior_subset hyi)).symm.trans
        (hxy.symm.trans (hGO x ⟨hUD hx, hxi⟩))) (hmix y hyi x (hUD hx))
    · exact hU hx hy ((hGO x ⟨hUD hx, hxi⟩).symm.trans (hxy.trans (hGO y ⟨hUD hy, hyi⟩)))
  have hloc : ∀ x ∈ G.domain, ∃ W ∈ 𝓝[G.domain] x, InjOn (⇑G) W := by
    rw [hGdom]
    intro x hx
    obtain ⟨U, hU, hUinj⟩ := hloc x hx
    exact ⟨U ∩ D.domain, Filter.inter_mem hU self_mem_nhdsWithin,
      hinjtransfer _ inter_subset_right (hUinj.mono inter_subset_left)⟩
  have hfibre : ∀ y : M, (G.domain ∩ ⇑G ⁻¹' {y}).encard ≤ 2 := by
    intro y
    rw [hGdom]
    by_cases hyΔ : y ∈ ⇑Δ '' E'
    · obtain ⟨x₀, hx₀, hx₀y⟩ := hyΔ
      have hsub : D.domain ∩ ⇑G ⁻¹' {y} ⊆ {x₀} := by
        rintro w ⟨hwD, hwy⟩
        have hwy' : ⇑G w = y := hwy
        by_cases hwE' : w ∈ E'
        · exact hΔinj hwE' hx₀ ((hGE' w hwE').symm.trans (hwy'.trans hx₀y.symm))
        · exfalso
          have hDw : ⇑D w = y := (hGout w hwE').symm.trans hwy'
          have hmem : y ∈ ⇑Δ '' E' ∩ ⇑D '' D.domain := ⟨⟨x₀, hx₀, hx₀y⟩, ⟨w, hwD, hDw⟩⟩
          rw [hΔmeet] at hmem
          obtain ⟨z, hz, hzy⟩ := hmem
          have hzE' : z ∈ E' := hE'closed.frontier_subset hz
          have hzw : z ≠ w := fun h => hwE' (h ▸ hzE')
          exact Set.disjoint_left.mp hfront hz
            ⟨hE'D hzE', z, hE'D hzE', w, hwD, hzw, rfl, hDw.trans hzy.symm⟩
      calc (D.domain ∩ ⇑G ⁻¹' {y}).encard
          ≤ ({x₀} : Set (EuclideanSpace ℝ (Fin 2))).encard := Set.encard_mono hsub
        _ = 1 := Set.encard_singleton x₀
        _ ≤ 2 := by norm_num
    · have hsub : D.domain ∩ ⇑G ⁻¹' {y} ⊆ D.domain ∩ ⇑D ⁻¹' {y} := by
        rintro w ⟨hwD, hwy⟩
        have hwy' : ⇑G w = y := hwy
        have hwE' : w ∉ E' := fun hwE' => hyΔ ⟨w, hwE', (hGE' w hwE').symm.trans hwy'⟩
        exact ⟨hwD, (hGout w hwE').symm.trans hwy'⟩
      exact (Set.encard_mono hsub).trans (hfiber y)
  have hfrontsub : frontier D.domain ⊆ D.domain \ E' := by
    intro x hx
    have hxD : x ∈ D.domain := D.frontier_subset_domain hx
    exact ⟨hxD, fun hxE' => (mem_interior_iff_notMem_frontier hxD).mp (hE'int hxE') hx⟩
  have hoff : EqOn (⇑G) (⇑D) (D.domain \ E') := fun x hx => hGout x hx.2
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
  have himage : ⇑G '' G.domain ⊆ ⇑D '' D.domain ∪ ⇑Δ '' E' := by
    rw [hGdom]
    rintro _ ⟨x, hx, rfl⟩
    by_cases hxE' : x ∈ E'
    · exact Or.inr ⟨x, hxE', (hGE' x hxE').symm⟩
    · exact Or.inl ⟨x, hx, (hGout x hxE').symm⟩
  have hΔBd : Disjoint (⇑Δ '' E') BdM := hVBd.mono_left hΔV
  have hmiss : Disjoint (doublePointSet (⇑G) G.domain) (Γ) := by
    rw [hdps]
    refine Set.disjoint_left.mpr fun y hy hycar => ?_
    obtain ⟨u, hu, v, hv, huv, huy, hvy⟩ := hy
    have hpreJ : ∀ w ∈ D.domain \ interior E', ⇑D w = y → w ∈ J := by
      intro w hw hwy
      have hwcar : ⇑D w ∈ Γ := by
        rw [hwy]
        exact hycar
      have hwpre : w ∈ D.domain ∩ (⇑D) ⁻¹' Γ := ⟨hw.1, hwcar⟩
      rw [hpre] at hwpre
      exact hwpre.resolve_right fun hwT => hw.2 (hTint hwT)
    exact huv (hinj (hJQ (hpreJ u hu huy)) (hJQ (hpreJ v hv hvy)) (huy.trans hvy.symm))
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
  have hSclosed : IsClosed (⇑D '' frontier E') :=
    ((hE'.isPolyhedron.isCompact.of_isClosed_subset isClosed_frontier
      hE'closed.frontier_subset).image_of_continuousOn
        (D.continuousOn.mono (hE'closed.frontier_subset.trans hE'D))).isClosed
  have hSdisj : Disjoint (doublePointSet (⇑D) (D.domain \ interior E'))
      (⇑D '' frontier E') := by
    refine Set.disjoint_left.mpr fun y hy hyS => ?_
    have hyG : y ∈ doublePointSet (⇑G) G.domain := by
      rw [hdps]
      exact hy
    obtain ⟨z, hz, hzy⟩ := hyS
    have hzE' : z ∈ E' := hE'closed.frontier_subset hz
    exact (hfibreOut y hyG ⟨hE'D hzE', hzy⟩).2 hzE'
  have hopenO := doublePointSet_mem_nhdsWithin_of_pullback (r := id)
    (O := D.domain \ interior E') (Q := D.domain \ interior E') (S := ⇑D '' frontier E')
    D.domainData.isPolyhedron.isCompact D.continuousOn hfiber
    (fun x hx => hx.1) (fun _ _ => rfl) (injOn_id _) (fun _ hx => hx)
    (fun x hx hxS => by
      have hxE' : x ∉ E' := fun hxE' => hxS ⟨x, hfrontE' x hxE' hx.2, rfl⟩
      exact Filter.mem_of_superset
        (Filter.inter_mem self_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds (hE'closed.isOpen_compl.mem_nhds hxE')))
        fun w hw => ⟨hw.1, fun hwi => hw.2 (interior_subset hwi)⟩)
    (fun x hx _ => ⟨x, hx, rfl⟩) hSclosed hSdisj
  have hopenin : ∀ y ∈ doublePointSet (⇑G) G.domain,
      doublePointSet (⇑G) G.domain ∈ 𝓝[doublePointSet (⇑D) D.domain] y := by
    rw [hdps]
    exact hopenO
  have hproperG : G.domain ∩ (⇑G) ⁻¹' BdM = frontier G.domain := by
    rw [hGdom]
    apply Subset.antisymm
    · rintro x ⟨hxD, hxB⟩
      by_cases hxE' : x ∈ E'
      · have hxΔB : Δ x ∈ BdM := by
          rw [← hGE' x hxE']
          exact hxB
        exact (Set.disjoint_left.mp hΔBd ⟨x, hxE', rfl⟩ hxΔB).elim
      · have hxDB : D x ∈ BdM := by
          rw [← hGout x hxE']
          exact hxB
        exact hproper.subset ⟨hxD, hxDB⟩
    · intro x hxfront
      refine ⟨D.frontier_subset_domain hxfront, ?_⟩
      change G x ∈ BdM
      rw [hoff (hfrontsub hxfront)]
      exact (hproper.superset hxfront).2
  have hfixed : EqOn (⇑G) (⇑D) (frontier D.domain) :=
    fun x hx => hoff (hfrontsub hx)
  have himageV : (⇑G) '' G.domain ⊆ (⇑D) '' D.domain ∪ V :=
    himage.trans (union_subset_union Subset.rfl hΔV)
  have hclopen : IsClopen (((↑) : doublePointSet (⇑D) D.domain → M) ⁻¹'
      doublePointSet (⇑G) G.domain) := by
    refine ⟨hcompact.isClosed.preimage continuous_subtype_val, ?_⟩
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    exact preimage_coe_mem_nhds_subtype.mpr (hopenin y hy)
  exact ⟨E', G, hE', hEE', hE'int, hQE', hGdom, hoff, hfixed, himageV,
    hproperG, hloc, hfibre, hdps, hdsub, hmiss, hcross, hclopen⟩


/-- The actual finite old branch family supplies isolation internally.
The result selects a strictly smaller subfamily of those same branches;
no new enumeration or numerical complexity witness is postulated. -/
theorem exists_disjoint_disk_replacement_finite_branches
    (D : FiniteSurfaceMap M) {BdM : Set M}
    (hloc : ∀ x ∈ D.domain, ∃ U ∈ 𝓝[D.domain] x, InjOn (⇑D) U)
    (hfiber : ∀ y, (D.domain ∩ (⇑D) ⁻¹' {y}).encard ≤ 2)
    (hproper : D.domain ∩ (⇑D) ⁻¹' BdM = frontier D.domain)
    (hnormal : ∀ y ∈ doublePointSet (⇑D) D.domain,
      ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
        HasPLNormalDoubleCrossingAt (⇑e ∘ ⇑D) (D.domain ∩ (⇑D) ⁻¹' e.source)
          (⇑e '' (e.source ∩ BdM)) (e y))
    {ι : Type*} [Fintype ι] (B : ι → Set M)
    (hcover : doublePointSet (⇑D) D.domain = ⋃ i, B i)
    (hconnected : ∀ i, IsConnected (B i)) (hclosed : ∀ i, IsClosed (B i))
    (hpairwise : Pairwise (fun i j => Disjoint (B i) (B j))) (c : ι)
    {J T Q E : Set Plane} {k : Plane → Plane}
    (hJ : IsPLSphere 1 J) (hT : IsPLSphere 1 T) (hJT : Disjoint J T)
    (hpre : D.domain ∩ (⇑D) ⁻¹' B c = J ∪ T)
    (hQ : IsPLBall 2 Q) (hQsub : Q ⊆ interior D.domain) (hfrontQ : frontier Q = J)
    (hclean : doublePointPreimage (⇑D) D.domain ∩ Q = J) (hinj : InjOn (⇑D) Q)
    (hE : IsPLBall 2 E) (hEint : E ⊆ interior D.domain) (hfrontE : frontier E = T)
    (hk : IsPLHomeomorphOn k E Q) (hkT : k '' T = J)
    (hkcompat : EqOn (⇑D) (⇑D ∘ k) T) (hdisjoint : Disjoint Q E)
    {V : Set M} (hV : IsOpen V) (hQV : (⇑D) '' Q ⊆ V) (hVBd : Disjoint V BdM) :
    ∃ (E' : Set Plane) (G : FiniteSurfaceMap M),
      IsDisjointDiskReplacement D G BdM (B c) V Q E E' ∧
        ∃ I : Finset ι, c ∉ I ∧ I.card < Fintype.card ι ∧
          doublePointSet (⇑G) G.domain = ⋃ i ∈ I, B i := by
  have hΓdouble : B c ⊆ doublePointSet (⇑D) D.domain := by
    rw [hcover]
    exact subset_iUnion B c
  have hrest : IsClosed (doublePointSet (⇑D) D.domain \ B c) :=
    AnnulusBandSplice.isClosed_sdiff_branch_of_finite_partition B hcover hclosed hpairwise c
  have hsourceRest := closed_source_double_remainder D hpre hrest
  obtain ⟨E', G, hG⟩ := exists_disjoint_disk_replacement D hloc hfiber hproper hnormal
    hΓdouble hJ hT hJT hpre hsourceRest hQ hQsub hfrontQ hclean hinj hE hEint hfrontE
    hk hkT hkcompat hdisjoint hV hQV hVBd
  obtain ⟨I, hcI, hcard, hnew⟩ :=
    AnnulusBandSplice.exists_strict_branch_subfamily B hcover hconnected
      hG.doublePointSet_subset hG.surviving_clopen c hG.branch_deleted
  exact ⟨E', G, hG, I, hcI, hcard, hnew⟩

end RauzyN4.AnnularDisjointDiskReplacement
