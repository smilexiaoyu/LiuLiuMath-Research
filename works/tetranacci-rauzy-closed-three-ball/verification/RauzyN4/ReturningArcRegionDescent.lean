import RauzyN4.ReturningArcBoundaryRegion
import RauzyN4.ReturningArcDescent

/-!
The same actual returning-arc construction, with simultaneous
preservation of every relatively clopen early region of the common
wall.  The existing Step interface is unchanged.  A single internally
constructed step has this universal extra property.
-/

noncomputable section
open Set Topology Classical
open scoped Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ReturningArcDescent

open RauzyN4.AnnularNormalization RauzyN4.ReturningAnnulusSource
open RauzyN4.ReturningAnnulusOuterModel RauzyN4.ReturningArcHolePreservation
open RauzyN4.AnnularCrossSeamReading RauzyN4.ReturningArcFiberReindex
open RauzyN4.AnnularBoundaryEndChart

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000

universe u v
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Model" => (ℝ × ℝ) × ℝ

theorem exists_step_of_actual_result_preserving_regions
    {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (D : FiniteSurfaceMap M) (κ : Source → Plane)
    (R : ReturningAnnulusOuterModel.Data D.domain κ)
    (j : M → F) (hj : Function.Injective j)
    {Bd B W : Set M}
    (hproper : D.domain ∩ (⇑D) ⁻¹' Bd = frontier D.domain)
    (hclean : ∀ x ∈ circle, D.domain ∩ (⇑D) ⁻¹' {D (κ (x, 1))} = {κ (x, 1)})
    (hcard : ∀ y, (D.domain ∩ (⇑D) ⁻¹' {y}).encard ≤ 2)
    (hnormal : ∀ y ∈ doublePointSet D D.domain,
      ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
        HasPLNormalDoubleCrossingAt (e ∘ D) (D.domain ∩ (⇑D) ⁻¹' e.source)
          (e '' (e.source ∩ Bd)) (e y))
    (hside : MapsTo (⇑D) D.domain W) (hearly : MapsTo (D ∘ κ) early B)
    (hbuffer : ∀ z ∈ D '' frontier D.domain, B ∈ 𝓝[Bd] z)
    {ι : Type v} [Fintype ι] (Δ : ι → Set M)
    (hcover : doublePointSet D D.domain = ⋃ i, Δ i)
    (hclosed : ∀ i, IsClosed (Δ i))
    (hdisjoint : Pairwise fun i k => Disjoint (Δ i) (Δ k)) (c : ι)
    (S : ReturningArcBranchResult.Data R (j ∘ relocate D R) (j '' Δ c))
    {U : Set M} {chart : Model → M}
    (T : CrossSeamTubeCore chart (D '' D.domain) (doublePointSet D D.domain) (Δ c) U)
    (C : PLSeamTubeChart M chart)
    (htubeSide : chart '' spliceCylinder ⊆ W)
    (htubeBd : chart '' spliceCylinder ∩ Bd = chart '' spliceEndDisks)
    (htubeBuffer : chart '' spliceEndDisks ⊆ B)
    (htubeBufferNhds : ∀ z ∈ chart '' spliceEndDisks, B ∈ 𝓝[Bd] z)
    (havoid : Disjoint (D '' (κ '' late)) (chart '' spliceCylinder)) :
    ∃ S : Step D κ Bd B W Δ c, PreservesEarlyRegions S := by
  let D₀ := relocate D R
  let A := S.A
  let Q := S.C
  let V := S.result
  let Y := finalDomain V.source D₀.domain
  have hD₀proper := relocate_proper D R hproper
  have hD₀clean := relocate_clean_late D R hclean
  have hD₀normal := relocate_normal D R hnormal
  have hD₀card : ∀ y, (D₀.domain ∩ (⇑D₀) ⁻¹' {y}).encard ≤ 2 := by
    intro y
    exact (relocate_fibers D R y).le.trans (hcard y)
  have hpre : D₀.domain ∩ (⇑D₀) ⁻¹' Δ c = A ∪ Q := by
    have heq : D₀.domain ∩ (j ∘ D₀) ⁻¹' (j '' Δ c) =
        D₀.domain ∩ (⇑D₀) ⁻¹' Δ c := by
      ext x
      constructor
      · rintro ⟨hx, y, hy, hyx⟩
        have hxΔ : D₀ x ∈ Δ c := hj hyx ▸ hy
        exact ⟨hx, hxΔ⟩
      · rintro ⟨hx, hxy⟩
        exact ⟨hx, D₀ x, hxy, rfl⟩
    exact heq.symm.trans S.preimage_eq
  have hmatching : EqOn (⇑D₀) (⇑D₀ ∘ S.pairing) A :=
    fun x hx => hj (S.matching hx)
  have hT₀ : CrossSeamTubeCore chart (D₀ '' D₀.domain)
      (doublePointSet D₀ D₀.domain) (Δ c) U := by
    change CrossSeamTubeCore chart ((relocate D R) '' (relocate D R).domain)
      (doublePointSet (relocate D R) (relocate D R).domain) (Δ c) U
    rw [relocate_image, relocate_doublePointSet]
    exact T
  have hLateImage₀ : D₀ '' (R.σ '' late) = D '' (κ '' late) := by
    change (D ∘ R.toOld) '' (R.σ '' late) = D '' (κ '' late)
    rw [image_comp, R.image_toOld late late_subset_annulus]
  have havoid₀ : Disjoint (D₀ '' (R.σ '' late)) (chart '' spliceCylinder) :=
    hLateImage₀.symm ▸ havoid
  obtain ⟨G, hGpl, hGval, hGproper, hGlate, hRead⟩ :=
    RauzyN4.ReturningArcActualReading.exists_reading_for_actual_result D₀ j hj V
      R.full_ball R.capped_param R.param R.early_outer
      S.left_ball S.right_ball S.disjoint S.left_cut S.right_cut
      S.pairing_pl hmatching hpre hD₀card hD₀proper hD₀clean hD₀normal
      hT₀ C htubeBd havoid₀
  have hGfib := RauzyN4.ReturningArcChartedNormalTransport.result_fibers_and_dpp
    j hj V R.subset_full S.left_subset S.right_subset hGval
  have hGdpp : doublePointSet G Y = doublePointSet D D.domain :=
    hGfib.2.trans (relocate_doublePointSet D R)
  have hGcard : ∀ y, (Y ∩ G ⁻¹' {y}).encard ≤ 2 :=
    fun y => (hGfib.1 y).le.trans (hD₀card y)
  have hGnormal := RauzyN4.ReturningArcChartedNormalTransport.result_normal_off_branch
    j hj V R.full_ball S.left_ball S.right_ball R.subset_full S.left_subset S.right_subset
    (fun x hx => (hGpl x hx).continuousWithinAt) hGval (hclosed c) hpre hD₀normal
  have hGclean := RauzyN4.ReturningArcChartedNormalTransport.result_clean_late_planar
    j hj V R.subset_full S.left_subset S.right_subset hGval hD₀clean
  have hGeq := RauzyN4.ReturningArcChartedNormalTransport.result_eq_reindex
    j hj V S.left_subset S.right_subset hGval
  have hρ := reindex_bijOn V.source V.left_inter V.right_inter V.outside_disjoint
    (R.subset_full.trans V.cover.symm.subset) S.left_subset S.right_subset
  have hGimage : G '' Y = D '' D.domain := by
    calc
      G '' Y = (D₀ ∘ reindex V.source) '' Y := hGeq.image_eq
      _ = D₀ '' D₀.domain := by
        change (D₀ ∘ reindex V.source) '' finalDomain V.source R.domain =
          D₀ '' R.domain
        rw [image_comp, hρ.image_eq]
      _ = D '' D.domain := relocate_image D R
  have hLateImage : G '' (V.ψ '' late) = D '' (κ '' late) := by
    rw [← hLateImage₀, image_image, image_image]
    apply image_congr
    intro p hp
    have hp1 : p = (p.1, (1 : ℝ)) := Prod.ext rfl hp.2
    change G (V.ψ p) = D₀ (R.σ p)
    rw [hp1]
    exact hGlate p.1 hp.1
  have hLateAvoid : Disjoint (G '' (V.ψ '' late)) (chart '' spliceCylinder) :=
    hLateImage.symm ▸ havoid
  have hpreF : D₀.domain ∩ (j ∘ D₀) ⁻¹' (j '' Bd) =
      frontier R.full ∪ R.σ '' late := by
    have hpreF' : D₀.domain ∩ (j ∘ D₀) ⁻¹' (j '' Bd) = frontier D₀.domain := by
      ext x
      constructor
      · rintro ⟨hx, y, hy, hyx⟩
        have hxBd : D₀ x ∈ Bd := hj hyx ▸ hy
        exact hD₀proper.subset ⟨hx, hxBd⟩
      · intro hx
        have hb := hD₀proper.symm.subset hx
        exact ⟨hb.1, D₀ x, hb.2, rfl⟩
    rw [hpreF']
    change frontier R.domain = frontier R.full ∪ R.σ '' late
    rw [R.frontier_eq, image_union, R.early_outer]
  have hcleanF : ∀ x ∈ circle,
      D₀.domain ∩ (j ∘ D₀) ⁻¹' {(j ∘ D₀) (R.σ (x, 1))} = {R.σ (x, 1)} := by
    intro x hx
    ext z
    constructor
    · rintro ⟨hz, hzf⟩
      exact (hD₀clean x hx).subset ⟨hz, hj hzf⟩
    · intro hz
      have h := (hD₀clean x hx).symm.subset hz
      exact ⟨h.1, congrArg j h.2⟩
  have hΓcyl : Δ c ⊆ chart '' spliceCylinder :=
    T.image_spliceCore.symm.subset.trans (image_mono spliceCore_subset_spliceCylinder)
  have hcutsAvoid : ∀ x ∈ circle, R.σ (x, 1) ∉ A ∪ Q := by
    intro x hx hcuts
    have hcyl := hΓcyl (hpre.symm.subset hcuts).2
    exact disjoint_left.mp havoid₀
      ⟨R.σ (x, 1), ⟨(x, 1), ⟨hx, rfl⟩, rfl⟩, rfl⟩ hcyl
  have hEarlyF := (RauzyN4.ReturningArcProper.result_proper V
    S.left_ball S.right_ball S.disjoint S.left_cut S.right_cut S.pairing_pl
    S.left_subset hpreF hcleanF hcutsAvoid).2
  have hD₀early : MapsTo (⇑D₀) (frontier R.full) B := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := R.early_outer.symm.subset hx
    change D (R.toOld (R.σ p)) ∈ B
    rw [R.pointwise p (early_subset_annulus hp)]
    exact hearly hp
  have hGearly : MapsTo G (V.ψ '' early) B := by
    rintro x ⟨p, hp, rfl⟩
    have hpY := V.parametrization.bijOn.mapsTo (early_subset_annulus hp)
    have hmem : j (G (V.ψ p)) ∈ (j ∘ D₀) '' frontier R.full := by
      change (j ∘ G) (V.ψ p) ∈ (j ∘ D₀) '' frontier R.full
      rw [hGval hpY]
      exact hEarlyF ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hqval⟩ := hmem
    exact hj hqval ▸ hD₀early hq
  obtain ⟨χ, Cχ, hχc, hχi, hcyl, hends, reading⟩ :
      ∃ (χ : Model → M) (Cχ : PLSeamTubeChart M χ),
        ContinuousOn χ spliceCylinder ∧ InjOn χ spliceCylinder ∧
        χ '' spliceCylinder = chart '' spliceCylinder ∧
        χ '' spliceEndDisks = chart '' spliceEndDisks ∧
        Nonempty (ChartedReading Y G χ) := by
    rcases hRead with h | h
    · exact ⟨chart, C, T.continuousOn_chart, T.injOn_chart, rfl, rfl, h⟩
    · obtain ⟨Cχ⟩ := nonempty_plSeamTubeChart_comp_crossQuarterTurn C
      refine ⟨chart ∘ crossQuarterTurn, Cχ,
        T.continuousOn_chart.comp continuous_crossQuarterTurn.continuousOn
          mapsTo_crossQuarterTurn_spliceCylinder,
        T.injOn_chart.comp injective_crossQuarterTurn.injOn
          mapsTo_crossQuarterTurn_spliceCylinder, ?_, ?_, h⟩
      · rw [image_comp, image_crossQuarterTurn_spliceCylinder]
      · rw [image_comp, image_crossQuarterTurn_spliceEndDisks]
  obtain ⟨reading⟩ := reading
  have hχBd : χ '' spliceCylinder ∩ Bd = χ '' spliceEndDisks := by
    rw [hcyl, hends]
    exact htubeBd
  have hχBuffer : χ '' spliceEndDisks ⊆ B := hends.subset.trans htubeBuffer
  have hχBufferNhds : ∀ z ∈ χ '' spliceEndDisks, B ∈ 𝓝[Bd] z :=
    fun z hz => htubeBufferNhds z (hends.subset hz)
  have hχSide : χ '' spliceCylinder ⊆ W := hcyl.subset.trans htubeSide
  have hχAvoid : Disjoint (G '' (V.ψ '' late)) (χ '' spliceCylinder) :=
    hcyl.symm ▸ hLateAvoid
  have hNewNormal := reading.normal_crossings hχi hχc hGpl Cχ
    (fun y hy hyout => hGnormal y hy (fun hyΓ => hyout
      (hcyl.symm.subset (hΓcyl hyΓ))))
  have hGcover : doublePointSet G Y = ⋃ i, Δ i := hGdpp.trans hcover
  have hselected : doublePointSet G Y ∩ χ '' spliceCylinder = Δ c := by
    rw [hGdpp, hcyl]
    apply Subset.antisymm
    · intro y hy
      exact T.double_inter_tube.subset ⟨hy.1, T.image_subset_tube hy.2⟩
    · intro y hy
      exact ⟨hcover.symm.subset (mem_iUnion.mpr ⟨c, hy⟩), hΓcyl hy⟩
  obtain ⟨J, hcJ, hstrict, hJ⟩ :=
    reading.finite_branch_descent hχi Δ hGcover hdisjoint c hselected
  have hNewLocal := reading.resolved_locallyInjective hχi hχc hGpl Cχ
    (fun y hy hyout => hGnormal y hy (fun hyΓ => hyout
      (hcyl.symm.subset (hΓcyl hyΓ)))) Δ hGcover hclosed hdisjoint c hselected
  have hNewPL := reading.isPLOn_resolved hGpl Cχ
  let D' : FiniteSurfaceMap M :=
    ⟨Y, surfaceDomain_of_standard_annulus V.parametrization, reading.resolved, hNewPL⟩
  have hLateSub : V.ψ '' late ⊆ Y :=
    image_subset_iff.mpr (V.parametrization.bijOn.mapsTo.mono_left late_subset_annulus)
  have hLateClean : ∀ x ∈ V.ψ '' late, Y ∩ G ⁻¹' {G x} = {x} := by
    rintro x ⟨p, hp, rfl⟩
    have hp1 : p = (p.1, (1 : ℝ)) := Prod.ext rfl hp.2
    rw [hp1]
    exact hGclean p.1 hp.1
  have hprotected := reading.protected_fiber hLateSub hχAvoid hLateClean
  have hEarlyFront : V.ψ '' early ⊆ frontier Y := by
    change V.ψ '' early ⊆ frontier (finalDomain V.source R.domain)
    rw [frontier_of_standard_annulus V.parametrization]
    exact image_mono subset_union_left
  have hEarlyNew := reading.mapsTo_boundary_buffer hEarlyFront hGearly hχBuffer
  have hGBuffer : ∀ z ∈ G '' frontier Y, B ∈ 𝓝[Bd] z := by
    rintro z ⟨x, hx, hxz⟩
    have hxY := (hGproper.symm.subset hx).1
    have hxBd := (hGproper.symm.subset hx).2
    obtain ⟨q, hq, hqz⟩ := hGimage.subset ⟨x, hxY, hxz⟩
    have hqBd : D q ∈ Bd := (hqz.trans hxz.symm).symm ▸ hxBd
    exact hbuffer z ⟨q, hproper.subset ⟨hq, hqBd⟩, hqz⟩
  refine ⟨{
    map := D', param := V.ψ, param_pl := V.parametrization
    proper := reading.proper_frontier hχi hGproper hχBd
    late_exact := ?_, early_buffer := ?_, late_clean := ?_
    boundary_buffer := reading.boundary_buffer_neighborhood hGBuffer hχBufferNhds
    image_side := ?_, fiber_le_two := reading.fiber_le_two hχi hGcard
    normal := hNewNormal
    locallyInjective := Covering.isLocallyInjective_domRestrict_iff.mp hNewLocal
    survivors := J, selected_omitted := hcJ, strict_decrease := hstrict, double_eq := hJ
  }, ?_⟩
  · intro x hx
    exact (hprotected (V.ψ (x, 1)) ⟨(x, 1), ⟨hx, rfl⟩, rfl⟩).1.trans
      ((hGlate x hx).trans (relocate_pointwise D R ⟨hx, zero_le_one, le_rfl⟩))
  · intro p hp
    exact hEarlyNew ⟨p, hp, rfl⟩
  · intro x hx
    exact (hprotected (V.ψ (x, 1)) ⟨(x, 1), ⟨hx, rfl⟩, rfl⟩).2
  · intro x hx
    change reading.resolved x ∈ W
    rcases reading.image_subset ⟨x, hx, rfl⟩ with hOld | hTube
    · obtain ⟨q, hq, hqx⟩ := hGimage.subset hOld
      exact hqx ▸ hside hq
    · exact hχSide hTube

  · intro Region hRegion hOldRegion
    have hD₀region : MapsTo (⇑D₀) (frontier R.full) Region := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := R.early_outer.symm.subset hx
      change D (R.toOld (R.σ p)) ∈ Region
      rw [R.pointwise p (early_subset_annulus hp)]
      exact hOldRegion hp
    have hGregion : MapsTo G (V.ψ '' early) Region := by
      rintro x ⟨p, hp, rfl⟩
      have hpY := V.parametrization.bijOn.mapsTo (early_subset_annulus hp)
      have hmem : j (G (V.ψ p)) ∈ (j ∘ D₀) '' frontier R.full := by
        change (j ∘ G) (V.ψ p) ∈ (j ∘ D₀) '' frontier R.full
        rw [hGval hpY]
        exact hEarlyF ⟨p, hp, rfl⟩
      obtain ⟨q, hq, hqval⟩ := hmem
      exact hj hqval ▸ hD₀region hq
    have hEndRegion := actual_end_disks_subset_early_region D R.old_param
      hproper hclean T htubeBd htubeBuffer hRegion hOldRegion
    have hχEndRegion : χ '' spliceEndDisks ⊆ Region := hends.subset.trans hEndRegion
    have hNewRegion := reading.mapsTo_boundary_buffer hEarlyFront hGregion hχEndRegion
    intro p hp
    exact hNewRegion ⟨p, hp, rfl⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_step_of_actual_branch_preserving_regions
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifold 3 L) :
    letI := combinatorialChartedSpace L hL
    ∀ (D : FiniteSurfaceMap L.space) (κ : Source → Plane),
      IsPLHomeomorphOn κ annulus D.domain →
      ∀ (Bd B W : Set L.space),
        D.domain ∩ (⇑D) ⁻¹' Bd = frontier D.domain →
        (∀ x ∈ circle, D.domain ∩ (⇑D) ⁻¹' {D (κ (x, 1))} = {κ (x, 1)}) →
        (∀ x ∈ D.domain, ∃ V ∈ 𝓝[D.domain] x, InjOn (⇑D) V) →
        (∀ y, (D.domain ∩ (⇑D) ⁻¹' {y}).encard ≤ 2) →
        (∀ y ∈ doublePointSet D D.domain,
          ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) L.space, y ∈ e.source ∧
            HasPLNormalDoubleCrossingAt (e ∘ D) (D.domain ∩ (⇑D) ⁻¹' e.source)
              (e '' (e.source ∩ Bd)) (e y)) →
        BoundarySideOn D W Bd →
        (∀ z ∈ D '' frontier D.domain, B ∈ 𝓝[Bd] z) →
        ∀ {ι : Type} [Fintype ι] (Δ : ι → Set L.space),
          doublePointSet D D.domain = ⋃ i, Δ i →
          (∀ i, IsClosed (Δ i)) →
          (Pairwise fun i k => Disjoint (Δ i) (Δ k)) →
          ∀ (c : ι) (γ : ℝ → L.space),
            IsPLHomeomorphOn (Subtype.val ∘ γ) (Icc 0 1) (Subtype.val '' Δ c) →
            Δ c ∩ Bd = {γ 0, γ 1} → (∃ S : Step D κ Bd B W Δ c, PreservesEarlyRegions S) := by
  letI := combinatorialChartedSpace L hL
  intro D κ hκ Bd B W hproper hclean hloc hcard hnormal hside hbuffer
    ι inst Δ hcover hclosed hdisjoint c γ hγ hends
  obtain ⟨R⟩ := exists_outer_model hκ
  let D₀ := relocate D R
  let f : Plane → E := Subtype.val ∘ D₀
  have hf : IsPiecewiseAffineOn f R.domain :=
    isPiecewiseAffineOn_val_comp_of_isPLOn L hL D₀.domain D₀.toFun D₀.isPLOn
  have hloc₀ := relocate_locallyInjective D R hloc
  have hlocf : IsLocallyInjective (R.domain.domRestrict f) := by
    apply Covering.isLocallyInjective_domRestrict_iff.mpr
    intro x hx
    obtain ⟨V, hV, hinj⟩ := hloc₀ x hx
    exact ⟨V, hV, fun a ha b hb hab => hinj ha hb (Subtype.ext hab)⟩
  have hcard₀ : ∀ y, (R.domain ∩ (⇑D₀) ⁻¹' {y}).encard ≤ 2 :=
    fun y => (relocate_fibers D R y).le.trans (hcard y)
  have hcardf : ∀ y, (R.domain ∩ f ⁻¹' {y}).encard ≤ 2 :=
    RauzyN4.AnnularPlaneTransport.fiber_card_postcomp_injective R.domain (⇑D₀)
      Subtype.val Subtype.val_injective hcard₀
  have hΓ : Δ c ⊆ doublePointSet D D.domain :=
    fun y hy => hcover.symm.subset (mem_iUnion.mpr ⟨c, hy⟩)
  have hvalDpp : doublePointSet f R.domain =
      Subtype.val '' doublePointSet D₀ D₀.domain :=
    doublePointSet_comp_of_injOn (⇑D₀) Subtype.val D₀.domain Subtype.val_injective.injOn
  have hΓf : Subtype.val '' Δ c ⊆ doublePointSet f R.domain := by
    rw [hvalDpp, relocate_doublePointSet]
    exact image_mono hΓ
  have hproper₀ := relocate_proper D R hproper
  have hproperf : R.domain ∩ f ⁻¹' (Subtype.val '' Bd) = frontier R.domain := by
    ext x
    constructor
    · rintro ⟨hx, y, hy, hyx⟩
      have hxBd : D₀ x ∈ Bd := Subtype.val_injective hyx ▸ hy
      exact hproper₀.subset ⟨hx, hxBd⟩
    · intro hx
      have h := hproper₀.symm.subset hx
      exact ⟨h.1, D₀ x, h.2, rfl⟩
  have hclean₀ := relocate_clean_late D R hclean
  have hcleanf : ∀ x ∈ circle,
      R.domain ∩ f ⁻¹' {f (R.σ (x, 1))} = {R.σ (x, 1)} := by
    intro x hx
    ext z
    constructor
    · rintro ⟨hz, hzf⟩
      exact (hclean₀ x hx).subset ⟨hz, Subtype.ext hzf⟩
    · intro hz
      have h := (hclean₀ x hx).symm.subset hz
      exact ⟨h.1, congrArg Subtype.val h.2⟩
  have hendsf : (Subtype.val '' Δ c) ∩ (Subtype.val '' Bd) =
      {(Subtype.val ∘ γ) 0, (Subtype.val ∘ γ) 1} := by
    rw [← image_inter Subtype.val_injective, hends, image_pair]
    simp only [Function.comp_apply]
  obtain ⟨S⟩ := RauzyN4.ReturningArcBranchResult.exists_data_of_actual_boundary_branch
    R hf hlocf hcardf hγ hΓf hendsf hproperf hcleanf
  have hγc : ContinuousOn γ (Icc 0 1) := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact hγ.isPiecewiseAffineOn.continuousOn
  have hγi : InjOn γ (Icc 0 1) := fun s hs t ht hst =>
    hγ.bijOn.injOn hs ht (congrArg Subtype.val hst)
  have hγimage : γ '' Icc (0 : ℝ) 1 = Δ c := by
    apply Subtype.val_injective.image_injective
    rw [← image_comp]
    exact hγ.image_eq
  have hγ0 : γ 0 ∈ Bd := (hends.symm.subset (Or.inl rfl)).2
  have hγ1 : γ 1 ∈ Bd := (hends.symm.subset (Or.inr rfl)).2
  have hγint : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ Bd := by
    intro t ht htB
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hpair := hends.subset ⟨hγimage.subset ⟨t, htI, rfl⟩, htB⟩
    rcases hpair with h0 | h1
    · exact (ne_of_gt ht.1) (hγi htI ⟨le_rfl, zero_le_one⟩ h0)
    · exact (ne_of_lt ht.2) (hγi htI ⟨zero_le_one, le_rfl⟩ h1)
  let K := κ '' late
  have hK : IsCompact K := late_isPolyhedron.isCompact.image_of_continuousOn
    (hκ.isPiecewiseAffineOn.continuousOn.mono late_subset_annulus)
  have hKP : K ⊆ D.domain :=
    image_subset_iff.mpr (hκ.bijOn.mapsTo.mono_left late_subset_annulus)
  have hKclean : ∀ x ∈ K, ∀ y ∈ D.domain, D y = D x → y = x := by
    rintro x ⟨p, hp, rfl⟩ y hy hyf
    have hp1 : p = (p.1, (1 : ℝ)) := Prod.ext rfl hp.2
    have hc : D.domain ∩ (⇑D) ⁻¹' {D (κ p)} = {κ p} := by
      rw [hp1]
      exact hclean p.1 hp.1
    exact mem_singleton_iff.mp (hc.subset ⟨hy, hyf⟩)
  obtain ⟨U, chart, T, ⟨C⟩, hchartPA, hTubeW, hTubeBd, hTubeNhds, hTubeB, hUavoid⟩ :=
    RauzyN4.AnnularBoundaryArcTube.exists_boundary_arc_tube L hL D Bd B W (Δ c)
      hproper hnormal hside hΓ hbuffer K hK hKP hKclean γ hγc hγi hγimage hγ0 hγ1 hγint
  have havoid : Disjoint (D '' (κ '' late)) (chart '' spliceCylinder) :=
    hUavoid.symm.mono_right T.image_subset_tube
  have hearly : MapsTo (D ∘ κ) early B := by
    intro p hp
    have hpFront : κ p ∈ frontier D.domain := by
      rw [frontier_of_standard_annulus hκ]
      exact ⟨p, Or.inl hp, rfl⟩
    have hpBd : D (κ p) ∈ Bd := (hproper.symm.subset hpFront).2
    exact mem_of_mem_nhdsWithin hpBd (hbuffer (D (κ p)) ⟨κ p, hpFront, rfl⟩)
  exact exists_step_of_actual_result_preserving_regions D κ R Subtype.val Subtype.val_injective
    hproper hclean hcard hnormal (image_subset_iff.mp hside.1) hearly hbuffer
    Δ hcover hclosed hdisjoint c S T C hTubeW hTubeBd hTubeB hTubeNhds havoid

theorem exists_step_of_actual_finite_branch_preserving_regions
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifold 3 L) :
    letI := combinatorialChartedSpace L hL
    ∀ (D : FiniteSurfaceMap L.space) (κ : Source → Plane),
      IsPLHomeomorphOn κ annulus D.domain →
      ∀ (Bd B W : Set L.space),
        D.domain ∩ (⇑D) ⁻¹' Bd = frontier D.domain →
        (∀ x ∈ circle, D.domain ∩ (⇑D) ⁻¹' {D (κ (x, 1))} = {κ (x, 1)}) →
        (∀ x ∈ D.domain, ∃ V ∈ 𝓝[D.domain] x, InjOn (⇑D) V) →
        (∀ y, (D.domain ∩ (⇑D) ⁻¹' {y}).encard ≤ 2) →
        (∀ y ∈ doublePointSet D D.domain,
          ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) L.space, y ∈ e.source ∧
            HasPLNormalDoubleCrossingAt (e ∘ D) (D.domain ∩ (⇑D) ⁻¹' e.source)
              (e '' (e.source ∩ Bd)) (e y)) →
        BoundarySideOn D W Bd →
        (∀ z ∈ D '' frontier D.domain, B ∈ 𝓝[Bd] z) →
        ∀ (T : RauzyN4.AnnularFiniteBranches.Data
          (Subtype.val '' doublePointSet D D.domain) (Subtype.val '' Bd))
          (c : T.Branch), (T.carrier c ∩ Subtype.val '' Bd).Nonempty →
          (∃ S : Step D κ Bd B W (T.inCarrier L.space) c, PreservesEarlyRegions S) := by
  letI := combinatorialChartedSpace L hL
  intro D κ hκ Bd B W hproper hclean hloc hcard hnormal hside hbuffer T c hc
  obtain ⟨hcover, hconnected, hclosed, hdisjoint, hrest⟩ :=
    RauzyN4.AnnularFiniteBranches.actual_branch_family_properties T
  obtain ⟨γ, hγ, hends⟩ := exists_actual_subtype_arc_parameter L hL D Bd T c hc
  exact exists_step_of_actual_branch_preserving_regions L hL D κ hκ Bd B W hproper hclean hloc hcard
    hnormal hside hbuffer (T.inCarrier L.space) hcover.symm hclosed hdisjoint c γ hγ hends

theorem exists_step_in_actual_double_preserving_regions
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) :
    let L := double 3 K
    let hL := isCombinatorialManifold_double_succ_succ K hK
    letI := combinatorialChartedSpace L hL
    let ι := simplicialMap K (glueEmbed₂ (boundaryComplex 3 K) id)
    let W := ((↑) : L.space → E × E × ℝ) ⁻¹' (ι '' K.space)
    let Bd := ((↑) : L.space → E × E × ℝ) ⁻¹' (ι '' (boundaryComplex 3 K).space)
    ∀ (D : FiniteSurfaceMap L.space) (κ : Source → Plane),
      IsPLHomeomorphOn κ annulus D.domain →
      ∀ (B : Set L.space),
        MapsTo (⇑D) D.domain W →
        D.domain ∩ (⇑D) ⁻¹' Bd = frontier D.domain →
        (∀ x ∈ circle, D.domain ∩ (⇑D) ⁻¹' {D (κ (x, 1))} = {κ (x, 1)}) →
        (∀ x ∈ D.domain, ∃ V ∈ 𝓝[D.domain] x, InjOn (⇑D) V) →
        (∀ y, (D.domain ∩ (⇑D) ⁻¹' {y}).encard ≤ 2) →
        (∀ y ∈ doublePointSet D D.domain,
          ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) L.space, y ∈ e.source ∧
            HasPLNormalDoubleCrossingAt (e ∘ D) (D.domain ∩ (⇑D) ⁻¹' e.source)
              (e '' (e.source ∩ Bd)) (e y)) →
        (∀ z ∈ D '' frontier D.domain, B ∈ 𝓝[Bd] z) →
        ∀ (T : RauzyN4.AnnularFiniteBranches.Data
          (Subtype.val '' doublePointSet D D.domain) (Subtype.val '' Bd))
          (c : T.Branch), (T.carrier c ∩ Subtype.val '' Bd).Nonempty →
          (∃ S : Step D κ Bd B W (T.inCarrier L.space) c, PreservesEarlyRegions S) := by
  intro L hL
  letI := combinatorialChartedSpace L hL
  intro ι W Bd D κ hκ B hmap hproper hclean hloc hcard hnormal hbuffer T c hc
  exact exists_step_of_actual_finite_branch_preserving_regions L hL D κ hκ Bd B W hproper hclean hloc hcard
    hnormal (boundarySideOn_double K hK hmap hproper) hbuffer T c hc


end RauzyN4.ReturningArcDescent
