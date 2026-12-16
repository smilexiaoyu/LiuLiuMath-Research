import RauzyN4.ReturningArcResolvedResult

/-!
Actual returning-arc tubes preserve the marked common-wall component.
Both end disks are connected and contain an old early-boundary double
value.  A relatively clopen region of the common wall containing the
old early boundary therefore contains both complete end disks.
-/

noncomputable section
open Set Topology Classical
open scoped Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ReturningArcDescent

open RauzyN4.AnnularNormalization RauzyN4.ReturningAnnulusSource
open RauzyN4.ReturningAnnulusOuterModel

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

universe u v
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Model" => (ℝ × ℝ) × ℝ

theorem connected_subset_of_relatively_clopen
    {M : Type u} [TopologicalSpace M] {C S R : Set M}
    (hS : IsConnected S) (hSC : S ⊆ C)
    (hR : IsClopen (((↑) : C → M) ⁻¹' R)) (hmeet : (S ∩ R).Nonempty) : S ⊆ R := by
  let Q : Set C := ((↑) : C → M) ⁻¹' S
  have himage : ((↑) : C → M) '' Q = S := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hx
    · intro x hx
      exact ⟨⟨x, hSC hx⟩, hx, rfl⟩
  have hQ : IsPreconnected Q := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [himage]
    exact hS.isPreconnected
  obtain ⟨x, hxS, hxR⟩ := hmeet
  have hsub := hQ.subset_isClopen hR
    ⟨(⟨x, hSC hxS⟩ : C), hxS, hxR⟩
  intro y hy
  exact hsub (show (⟨y, hSC hy⟩ : C) ∈ Q from hy)

theorem boundary_double_mem_early_image
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (D : FiniteSurfaceMap M) {κ : Source → Plane}
    (hκ : IsPLHomeomorphOn κ annulus D.domain) {Bd : Set M}
    (hproper : D.domain ∩ (⇑D) ⁻¹' Bd = frontier D.domain)
    (hclean : ∀ x ∈ circle, D.domain ∩ (⇑D) ⁻¹' {D (κ (x, 1))} = {κ (x, 1)})
    {y : M} (hy : y ∈ doublePointSet D D.domain) (hyBd : y ∈ Bd) :
    y ∈ D '' (κ '' early) := by
  obtain ⟨a, ha, b, hb, hab, hay, hby⟩ := hy
  have haBd : D a ∈ Bd := hay.symm ▸ hyBd
  have haFront := hproper.subset ⟨ha, haBd⟩
  rw [frontier_of_standard_annulus hκ] at haFront
  obtain ⟨p, hp, hpa⟩ := haFront
  rcases hp with hpEarly | hpLate
  · exact ⟨κ p, ⟨p, hpEarly, rfl⟩, (congrArg D hpa).trans hay⟩
  · have hp1 : p = (p.1, (1 : ℝ)) := Prod.ext rfl hpLate.2
    have hcleanp : D.domain ∩ (⇑D) ⁻¹' {D (κ p)} = {κ p} := by
      rw [hp1]
      exact hclean p.1 hpLate.1
    have hpy : D (κ p) = y := (congrArg D hpa).trans hay
    have ha' : a = κ p := mem_singleton_iff.mp
      (hcleanp.subset ⟨ha, hay.trans hpy.symm⟩)
    have hb' : b = κ p := mem_singleton_iff.mp
      (hcleanp.subset ⟨hb, hby.trans hpy.symm⟩)
    exact (hab (ha'.trans hb'.symm)).elim

theorem actual_end_disks_subset_early_region
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (D : FiniteSurfaceMap M) {κ : Source → Plane}
    (hκ : IsPLHomeomorphOn κ annulus D.domain)
    {Bd B Region Γ U : Set M} {chart : Model → M}
    (hproper : D.domain ∩ (⇑D) ⁻¹' Bd = frontier D.domain)
    (hclean : ∀ x ∈ circle, D.domain ∩ (⇑D) ⁻¹' {D (κ (x, 1))} = {κ (x, 1)})
    (T : CrossSeamTubeCore chart (D '' D.domain) (doublePointSet D D.domain) Γ U)
    (htubeBd : chart '' spliceCylinder ∩ Bd = chart '' spliceEndDisks)
    (htubeB : chart '' spliceEndDisks ⊆ B)
    (hRegion : IsClopen (((↑) : ↥(B ∩ Bd) → M) ⁻¹' Region))
    (hOld : MapsTo (D ∘ κ) early Region) :
    chart '' spliceEndDisks ⊆ Region := by
  have hOldImage : D '' (κ '' early) ⊆ Region := by
    rw [image_image]
    exact image_subset_iff.mpr hOld
  have hzero : ((0 : ℝ), (0 : ℝ)) ∈ spliceSquare := by
    change (0 : ℝ) ∈ Icc (-1) 1 ∧ (0 : ℝ) ∈ Icc (-1) 1
    norm_num
  have hlevel (t : ℝ) (ht : t ∈ ({0, 1} : Set ℝ)) :
      chart '' (spliceSquare ×ˢ ({t} : Set ℝ)) ⊆ Region := by
    have htI : t ∈ Icc (0 : ℝ) 1 := by
      rcases ht with h0 | h1
      · rw [h0]
        exact ⟨le_rfl, zero_le_one⟩
      · rw [h1]
        exact ⟨zero_le_one, le_rfl⟩
    have hLevelCyl : spliceSquare ×ˢ ({t} : Set ℝ) ⊆ spliceCylinder := by
      rintro p ⟨hp, hpt⟩
      refine ⟨hp, ?_⟩
      rw [hpt]
      exact htI
    have hLevelEnds : spliceSquare ×ˢ ({t} : Set ℝ) ⊆ spliceEndDisks := by
      rintro p ⟨hp, hpt⟩
      refine ⟨hp, ?_⟩
      rw [hpt]
      exact ht
    have hConn : IsConnected (chart '' (spliceSquare ×ˢ ({t} : Set ℝ))) :=
      (isPLBall_spliceSquare.isConnected.prod isConnected_singleton).image chart
        (T.continuousOn_chart.mono hLevelCyl)
    have hSub : chart '' (spliceSquare ×ˢ ({t} : Set ℝ)) ⊆ B ∩ Bd := by
      intro y hy
      have hyEnd := image_mono hLevelEnds hy
      exact ⟨htubeB hyEnd, (htubeBd.symm.subset hyEnd).2⟩
    have hyLevel : chart ((0, 0), t) ∈ chart '' (spliceSquare ×ˢ ({t} : Set ℝ)) :=
      ⟨((0, 0), t), ⟨hzero, rfl⟩, rfl⟩
    have hyΓ : chart ((0, 0), t) ∈ Γ :=
      T.image_spliceCore.subset ⟨((0, 0), t), ⟨rfl, htI⟩, rfl⟩
    have hyDouble : chart ((0, 0), t) ∈ doublePointSet D D.domain :=
      (T.double_inter_tube.symm.subset hyΓ).1
    have hyRegion : chart ((0, 0), t) ∈ Region := hOldImage
      (boundary_double_mem_early_image D hκ hproper hclean hyDouble (hSub hyLevel).2)
    exact connected_subset_of_relatively_clopen hConn hSub hRegion
      ⟨chart ((0, 0), t), hyLevel, hyRegion⟩
  rintro y ⟨p, hp, rfl⟩
  exact hlevel p.2 hp.2 ⟨p, ⟨hp.1, rfl⟩, rfl⟩

/-- One actual step preserves every relatively clopen early region
of the same common wall.  The region is not an extra surgery input. -/
def PreservesEarlyRegions
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {D : FiniteSurfaceMap M} {κ : Source → Plane} {Bd B W : Set M}
    {ι : Type v} [Fintype ι] {Δ : ι → Set M} {c : ι}
    (S : Step D κ Bd B W Δ c) : Prop :=
  ∀ Region : Set M,
    IsClopen (((↑) : ↥(B ∩ Bd) → M) ⁻¹' Region) →
    MapsTo (D ∘ κ) early Region → MapsTo (S.map ∘ S.param) early Region

end RauzyN4.ReturningArcDescent
