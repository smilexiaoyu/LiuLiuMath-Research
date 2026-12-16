import RauzyN4.RelativeAnnulusSeam
import RauzyN4.AnnularNeighborhoodPath
import RauzyN4.TwoArcNullBoundaryDisk

/-!
An actual meridian disk for the actual neighborhood of a proper
embedded annulus.  The two boundary traces, complementary seam
coordinates, transverse arc, matching path class, simple PL closing
arc, and proper embedded disk are all constructed internally.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualAnnularMeridian

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ Icc (0 : ℝ) 1

private theorem circle_isPLSphere : IsPLSphere 1 Circle := by
  change IsPLSphere 1 (stdSimplexBoundary 2)
  rw [← simplexBoundary_stdVertices_space 1]
  exact isPLSphere_simplexBoundary_std 1

structure Data
    {N : Geometry.SimplicialComplex ℝ E} {U : Set E}
    {f : (Fin 3 → ℝ) × ℝ → E}
    {C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U}
    (S : RelativeAnnulusSeam.Coordinates C) where
  base : Fin 3 → ℝ
  base_mem : base ∈ Circle
  crossing : ℝ → E
  crossing_homeomorph : IsPLHomeomorphOn crossing (Icc (0 : ℝ) 1)
    (crossing '' Icc (0 : ℝ) 1)
  crossing_in_trace : MapsTo crossing (Icc (0 : ℝ) 1) S.trace0.space
  crossing_zero : crossing 0 = S.complementMap (base, 0)
  crossing_one : crossing 1 = S.complementMap (base, 1)
  crossing_height : ∀ t ∈ Icc (0 : ℝ) 1,
    (Function.invFunOn S.trace0Map Cylinder (crossing t)).2 = t
  disk : Set E
  parameter : (Fin 3 → ℝ) → E
  disk_homeomorph : IsPLHomeomorphOn parameter (stdSimplex ℝ (Fin 3)) disk
  disk_in_neighborhood : disk ⊆ C.neighborhood.space
  disk_in_region : disk ⊆ U
  disk_boundary : disk ∩ (boundaryComplex 3 C.neighborhood).space =
    crossing '' Icc (0 : ℝ) 1 ∪
      (fun t : ℝ => S.complementMap (base, t)) '' Icc (0 : ℝ) 1
  parameter_boundary : parameter '' stdSimplexBoundary 2 =
    crossing '' Icc (0 : ℝ) 1 ∪
      (fun t : ℝ => S.complementMap (base, t)) '' Icc (0 : ℝ) 1
  disk_trace0 : disk ∩ S.trace0.space = crossing '' Icc (0 : ℝ) 1
  disk_trace1 : disk ∩ S.trace1.space =
    (fun t : ℝ => S.complementMap (base, t)) '' Icc S.lowerLevel S.upperLevel

/-- The coordinates are actual output of the cut construction; the
meridian disk itself is produced here, without any additional
three-dimensional product or disk-filling hypothesis. -/
theorem exists_for_coordinates
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (hNor : IsOrientable 3 N)
    {U : Set E} {f : (Fin 3 → ℝ) × ℝ → E}
    (C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U)
    (hf : IsPLHomeomorphOn f Cylinder (f '' Cylinder))
    (S : RelativeAnnulusSeam.Coordinates C) : Nonempty (Data S) := by
  letI : Finite C.neighborhood.faces := C.finite_neighborhood.to_subtype
  let A := S.trace0.space
  let W := C.neighborhood.space
  have hAbd : A ⊆ (boundaryComplex 3 C.neighborhood).space :=
    fun _ hx => (S.trace0_boundary hx).1
  have hAW : A ⊆ W := hAbd.trans (boundaryComplex_space_subset 3 C.neighborhood)
  have hBbd : S.complement.space ⊆ (boundaryComplex 3 C.neighborhood).space :=
    fun _ hx => S.complement_cover.subset (Or.inr hx)
  have hBW : S.complement.space ⊆ W :=
    hBbd.trans (boundaryComplex_space_subset 3 C.neighborhood)
  have hΓA : f '' (Circle ×ˢ {(0 : ℝ)}) ⊆ A := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := S.core0_eq.symm.subset hx
    apply S.trace0_product.bijOn.mapsTo
    refine ⟨hp.1, ?_⟩
    have hp2 : p.2 = S.core0Level := hp.2
    rw [hp2]
    exact ⟨S.core0Level_mem.1.le, S.core0Level_mem.2.le⟩
  obtain ⟨z, hz⟩ := circle_isPLSphere.nonempty
  let β : ℝ → E := fun t => S.complementMap (z, t)
  obtain ⟨hβpl, hβtouch⟩ := S.crossing_arc hz
  have hβA0 : β 0 ∈ A := (hβtouch 0 ⟨le_rfl, zero_le_one⟩).mpr (Or.inl rfl)
  have hβA1 : β 1 ∈ A := (hβtouch 1 ⟨zero_le_one, le_rfl⟩).mpr (Or.inr rfl)
  let a : A := ⟨β 0, hβA0⟩
  let b : A := ⟨β 1, hβA1⟩
  let i := ContinuousMap.inclusion hAW
  let pβ : Path (i a) (i b) :=
    { toFun := fun t => ⟨β t, hBW (S.complement_product.bijOn.mapsTo ⟨hz, t.property⟩)⟩
      continuous_toFun := (S.complement_product.isPiecewiseAffineOn.continuousOn.comp_continuous
        (continuous_const.prodMk continuous_subtype_val)
        (fun t => ⟨hz, t.property⟩)).subtype_mk _
      source' := rfl
      target' := rfl }
  have ha : (S.trace0_product.homeomorph.symm a).val.2 = 0 :=
    (S.crossing_endpoint_heights hz).1
  have hb : (S.trace0_product.homeomorph.symm b).val.2 = 1 :=
    (S.crossing_endpoint_heights hz).2
  obtain ⟨q, hqpl, hqhom, hqheight⟩ :=
    AnnularNeighborhoodPath.exists_simple_crossing_matching_path C hf S.trace0_product
      hAW hΓA ha hb pβ
  let α : ℝ → E := fun t => (q.extend t : E)
  let pα : Path (i a) (i b) := q.map i.continuous
  have hαpl : IsPLHomeomorphOn α (Icc (0 : ℝ) 1) (α '' Icc (0 : ℝ) 1) := hqpl
  have hαmap : MapsTo α (Icc (0 : ℝ) 1) A := fun t _ => (q.extend t).property
  have hα0 : α 0 = β 0 := congrArg Subtype.val q.extend_zero
  have hα1 : α 1 = β 1 := congrArg Subtype.val q.extend_one
  have hαheight : ∀ t ∈ Icc (0 : ℝ) 1,
      (Function.invFunOn S.trace0Map Cylinder (α t)).2 = t := by
    intro t ht
    change (Function.invFunOn S.trace0Map Cylinder (q.extend t : E)).2 = t
    rw [q.extend_extends' ⟨t, ht⟩]
    exact hqheight ⟨t, ht⟩
  have hpαpl : IsPLHomeomorphOn (TwoArcNullBoundaryDisk.pathValue pα)
      (Icc (0 : ℝ) 1) (TwoArcNullBoundaryDisk.pathArc pα) := hαpl
  have hpβeq : EqOn (TwoArcNullBoundaryDisk.pathValue pβ) β (Icc (0 : ℝ) 1) := by
    intro t ht
    exact congrArg Subtype.val (pβ.extend_extends' ⟨t, ht⟩)
  have hpβimage : TwoArcNullBoundaryDisk.pathArc pβ = β '' Icc (0 : ℝ) 1 :=
    hpβeq.image_eq
  have hpβpl : IsPLHomeomorphOn (TwoArcNullBoundaryDisk.pathValue pβ)
      (Icc (0 : ℝ) 1) (TwoArcNullBoundaryDisk.pathArc pβ) := by
    rw [hpβimage]
    exact hβpl.congr hpβeq
  have hinter : TwoArcNullBoundaryDisk.pathArc pα ∩ TwoArcNullBoundaryDisk.pathArc pβ =
      {((i a : W) : E), ((i b : W) : E)} := by
    apply Subset.antisymm
    · rintro x ⟨⟨s, hs, hsx⟩, hxβ⟩
      have hxA : x ∈ A := hsx ▸ hαmap hs
      rw [hpβimage] at hxβ
      obtain ⟨t, ht, htx⟩ := hxβ
      have htA : β t ∈ A := htx.symm ▸ hxA
      rcases (hβtouch t ht).mp htA with ht0 | ht1
      · subst t
        exact Or.inl htx.symm
      · subst t
        exact Or.inr htx.symm
    · intro x hx
      rcases hx with hxa | hxb
      · have hxe : x = ((i a : W) : E) := hxa
        subst x
        exact ⟨⟨0, ⟨le_rfl, zero_le_one⟩, congrArg Subtype.val pα.extend_zero⟩,
          ⟨0, ⟨le_rfl, zero_le_one⟩, congrArg Subtype.val pβ.extend_zero⟩⟩
      · have hxe : x = ((i b : W) : E) := hxb
        subst x
        exact ⟨⟨1, ⟨zero_le_one, le_rfl⟩, congrArg Subtype.val pα.extend_one⟩,
          ⟨1, ⟨zero_le_one, le_rfl⟩, congrArg Subtype.val pβ.extend_one⟩⟩
  have hboundary : TwoArcNullBoundaryDisk.pathArc pα ∪ TwoArcNullBoundaryDisk.pathArc pβ ⊆
      (boundaryComplex 3 C.neighborhood).space := by
    intro x hx
    rcases hx with hxα | hxβ
    · obtain ⟨t, ht, rfl⟩ := hxα
      exact hAbd (hαmap ht)
    · rw [hpβimage] at hxβ
      obtain ⟨t, ht, rfl⟩ := hxβ
      exact hBbd (S.complement_product.bijOn.mapsTo ⟨hz, ht⟩)
  have hWN : W ⊆ N.space := fun _ hx => (C.neighborhood_region hx).1
  have horW : IsOrientable 3 C.neighborhood :=
    IsOrientable.of_space_subset N C.neighborhood hWN hN C.neighborhood_manifold hNor
  obtain ⟨D, r, hr, hDW, hDB, hrB⟩ :=
    TwoArcNullBoundaryDisk.exists_proper_disk_of_homotopic_pl_arcs C.neighborhood
      C.neighborhood_manifold horW pα pβ hpαpl hpβpl hinter hqhom hboundary
  change D ∩ (boundaryComplex 3 C.neighborhood).space =
    α '' Icc (0 : ℝ) 1 ∪ TwoArcNullBoundaryDisk.pathArc pβ at hDB
  rw [hpβimage] at hDB
  change r '' stdSimplexBoundary 2 =
    α '' Icc (0 : ℝ) 1 ∪ TwoArcNullBoundaryDisk.pathArc pβ at hrB
  rw [hpβimage] at hrB
  have hDtrace0 : D ∩ A = α '' Icc (0 : ℝ) 1 := by
    apply Subset.antisymm
    · rintro x ⟨hxD, hxA⟩
      rcases hDB.subset ⟨hxD, hAbd hxA⟩ with hxα | hxβ
      · exact hxα
      · obtain ⟨t, ht, htx⟩ := hxβ
        have htA : β t ∈ A := htx.symm ▸ hxA
        rcases (hβtouch t ht).mp htA with ht0 | ht1
        · subst t
          exact ⟨0, ⟨le_rfl, zero_le_one⟩, hα0.trans htx⟩
        · subst t
          exact ⟨1, ⟨zero_le_one, le_rfl⟩, hα1.trans htx⟩
    · intro x hxα
      exact ⟨(hDB.symm.subset (Or.inl hxα)).1, by
        obtain ⟨t, ht, rfl⟩ := hxα
        exact hαmap ht⟩
  have hβtrace1 : ∀ t ∈ Icc (0 : ℝ) 1,
      β t ∈ S.trace1.space ↔ t ∈ Icc S.lowerLevel S.upperLevel := by
    intro t ht
    constructor
    · intro hmem
      rw [S.trace1_band] at hmem
      obtain ⟨p, hp, hpt⟩ := hmem
      have hpC : p ∈ Cylinder := ⟨hp.1, by
        constructor <;> linarith [hp.2.1, hp.2.2, S.lower_pos, S.upper_lt_one]⟩
      have he := S.complement_product.bijOn.injOn hpC ⟨hz, ht⟩ hpt
      have htime : p.2 = t := congrArg Prod.snd he
      exact htime ▸ hp.2
    · intro htab
      rw [S.trace1_band]
      exact ⟨(z, t), ⟨hz, htab⟩, rfl⟩
  have hDtrace1 : D ∩ S.trace1.space = β '' Icc S.lowerLevel S.upperLevel := by
    apply Subset.antisymm
    · rintro x ⟨hxD, hxQ⟩
      rcases hDB.subset ⟨hxD, (S.trace1_boundary hxQ).1⟩ with hxα | hxβ
      · obtain ⟨t, ht, htx⟩ := hxα
        have hxA : x ∈ A := htx ▸ hαmap ht
        exact (disjoint_left.mp S.trace_disjoint hxA hxQ).elim
      · obtain ⟨t, ht, htx⟩ := hxβ
        have htQ : β t ∈ S.trace1.space := htx.symm ▸ hxQ
        exact ⟨t, (hβtrace1 t ht).mp htQ, htx⟩
    · rintro x ⟨t, ht, rfl⟩
      have htI : t ∈ Icc (0 : ℝ) 1 := by
        constructor <;> linarith [ht.1, ht.2, S.lower_pos, S.upper_lt_one]
      exact ⟨(hDB.symm.subset (Or.inr ⟨t, htI, rfl⟩)).1,
        (hβtrace1 t htI).mpr ht⟩
  exact ⟨{
    base := z
    base_mem := hz
    crossing := α
    crossing_homeomorph := hαpl
    crossing_in_trace := hαmap
    crossing_zero := hα0
    crossing_one := hα1
    crossing_height := hαheight
    disk := D
    parameter := r
    disk_homeomorph := hr
    disk_in_neighborhood := hDW
    disk_in_region := fun _ hx => (C.neighborhood_region (hDW hx)).2
    disk_boundary := hDB
    parameter_boundary := hrB
    disk_trace0 := hDtrace0
    disk_trace1 := hDtrace1 }⟩

/-- The complete original-input consumer.  All surface coordinates,
closing paths and the actual meridian disk are produced internally. -/
theorem exists_actual_meridian
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (hNor : IsOrientable 3 N)
    {U : Set E} {f : (Fin 3 → ℝ) × ℝ → E}
    (C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U)
    (hf : IsPLHomeomorphOn f Cylinder (f '' Cylinder))
    (hproper : ∀ p ∈ Cylinder,
      f p ∈ (boundaryComplex 3 N).space ↔ p.2 = 0 ∨ p.2 = 1) :
    ∃ S : RelativeAnnulusSeam.Coordinates C, Nonempty (Data S) := by
  obtain ⟨S⟩ := RelativeAnnulusSeam.exists_coordinates N hN hNor C hf hproper
  exact ⟨S, exists_for_coordinates N hN hNor C hf S⟩

end RauzyN4.ActualAnnularMeridian
