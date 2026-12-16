import RauzyN4.WalledDiskPrismFaces
import RauzyN4.SurfaceProperArcBandCut
import RauzyN4.WalledArcEndpointComponents
import RauzyN4.ActualSurfaceProductSeams

/-!
The marked disk prism is cut once, at its actual middle quarter band.
Both horizontal surfaces are cut at that very same band.  Their finite
connected complements, Euler increments, inclusion in the same actual
three-dimensional remainder and precise old-wall trace are constructed
internally.  No comparison, connectivity or component correspondence
is supplied as a new cut assumption.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open RauzyN4.WalledSurfaceCobordism
open RauzyN4.WalledDiskPrism

namespace RauzyN4.WalledDiskQuarterCut

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000

local instance : DecidableEq E3 := Classical.decEq _
local instance : DecidableEq (Fin 3 → ℝ) := Classical.decEq _

abbrev band : Set ℝ := SurfaceProperArcBandCut.band
abbrev ends : Set ℝ := SurfaceProperArcBandCut.ends

variable {D : WalledSurfaceCobordism.Data} {A : Set E3} {γ : ℝ → E3}
  {B : WalledArcBoundary.Data D A γ} {Q : WalledArcDiskMarking.Data D B}

structure Data (P : WalledDiskPrism.Data Q) where
  source : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)
  finite_source : source.faces.Finite
  source_space : source.space = Disk
  source_ball : IsPLBall 2 source.space
  source_boundary : (boundaryComplex 2 source).space = WalledDiskPrism.Circle
  cut : ActualSurfaceProductCut.Data D.carrier source P.normalMap (1 / 4) (3 / 4)
  earlyCut : SurfaceProperArcBandCut.Data D.early P.earlyNormal
  lateCut : SurfaceProperArcBandCut.Data D.late P.lateNormal
  early_subset : earlyCut.remainder.space ⊆ cut.remainder.space
  late_subset : lateCut.remainder.space ⊆ cut.remainder.space
  disjoint_faces : Disjoint earlyCut.remainder.space lateCut.remainder.space
  neighborhood_space : cut.neighborhood.space = P.normalMap '' (Disk ×ˢ band)
  early_trace : cut.neighborhood.space ∩ D.early.space = SurfaceProperArcBandCut.neighborhood P.earlyNormal
  late_trace : cut.neighborhood.space ∩ D.late.space = SurfaceProperArcBandCut.neighborhood P.lateNormal
  early_seam : cut.neighborhood.space ∩ earlyCut.remainder.space = SurfaceProperArcBandCut.seam P.earlyNormal
  late_seam : cut.neighborhood.space ∩ lateCut.remainder.space = SurfaceProperArcBandCut.seam P.lateNormal
  seam : cut.neighborhood.space ∩ cut.remainder.space = P.normalMap '' (Disk ×ˢ ends)
  old_wall_trace : cut.neighborhood.space ∩ D.walls =
    D.wall '' ((P.end0 '' band) ×ˢ I) ∪ D.wall '' ((P.end1 '' band) ×ˢ I)

namespace Data

variable {P : WalledDiskPrism.Data Q} (T : Data P)

theorem normal_product : IsPLHomeomorphOn P.normalMap (T.source.space ×ˢ I) P.outer.neighborhood.space := by
  rw [T.source_space]
  exact P.normal_product

theorem normal_proper (p : (Fin 3 → ℝ) × ℝ) (hp : p ∈ T.source.space ×ˢ I) :
    P.normalMap p ∈ (boundaryComplex 3 D.carrier).space ↔ p.1 ∈ (boundaryComplex 2 T.source).space := by
  rw [T.source_boundary]
  exact P.normal_proper ⟨T.source_space.subset hp.1, hp.2⟩

theorem early_orientable : letI : Finite T.earlyCut.remainder.faces := T.earlyCut.finite_remainder.to_subtype
    IsOrientable 2 T.earlyCut.remainder := by
  letI : Finite D.early.faces := D.finite_early.to_subtype
  letI : Finite T.earlyCut.remainder.faces := T.earlyCut.finite_remainder.to_subtype
  exact D.early_orientable.of_space_subset D.early T.earlyCut.remainder T.earlyCut.remainder_subset
    D.early_manifold T.earlyCut.manifold

theorem late_orientable : letI : Finite T.lateCut.remainder.faces := T.lateCut.finite_remainder.to_subtype
    IsOrientable 2 T.lateCut.remainder := by
  letI : Finite D.late.faces := D.finite_late.to_subtype
  letI : Finite T.lateCut.remainder.faces := T.lateCut.finite_remainder.to_subtype
  exact D.late_orientable.of_space_subset D.late T.lateCut.remainder T.lateCut.remainder_subset
    D.late_manifold T.lateCut.manifold

theorem neighborhood_subset_outer : T.cut.neighborhood.space ⊆ P.outer.neighborhood.space := by
  rw [T.neighborhood_space]
  rintro x ⟨p, hp, rfl⟩
  exact P.normal_product.bijOn.mapsTo ⟨hp.1, SurfaceProperArcBandCut.band_subset_interval hp.2⟩

end Data

/-- Both early boundary labels are transported through the actual
whole old wall.  Every subsequent finite cut uses the one produced
normal quarter band of the same prism. -/
theorem exists_actual_quarter_cut
    (D : WalledSurfaceCobordism.Data) {A : Set E3} {γ : ℝ → E3}
    (B : WalledArcBoundary.Data D A γ) (Q : WalledArcDiskMarking.Data D B)
    (P : WalledDiskPrism.Data Q)
    (c₀ c₁ : ConnectedComponents (boundaryComplex 2 D.late).space) (hc : c₁ ≠ c₀)
    (hγ₀ : γ 0 ∈ (connectedComponentComplex (boundaryComplex 2 D.late) c₀).space)
    (hγ₁ : γ 1 ∈ (connectedComponentComplex (boundaryComplex 2 D.late) c₁).space) :
    Nonempty (Data P) := by
  letI : Finite D.carrier.faces := D.finite_carrier.to_subtype
  letI : Finite D.early.faces := D.finite_early.to_subtype
  letI : Finite D.late.faces := D.finite_late.to_subtype
  obtain ⟨K, hKfin, hKs⟩ := (isPLBall_stdSimplex 2).isPolyhedron.exists_simplicialComplex
  letI quarterSourceDecidableEq : DecidableEq (Fin (2 + 1) → ℝ) := Classical.decEq _
  letI : Finite K.faces := hKfin.to_subtype
  have hKball : IsPLBall 2 K.space := hKs.symm ▸ isPLBall_stdSimplex 2
  have hid : IsPLHomeomorphOn (id : (Fin 3 → ℝ) → (Fin 3 → ℝ)) Disk K.space := by
    rw [hKs]
    exact (isPLBall_stdSimplex 2).isPolyhedron.isPLHomeomorphOn_id
  have hKb : (boundaryComplex 2 K).space = WalledDiskPrism.Circle := by
    rw [boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex K hid,
      simplexBoundary_stdVertices_space, image_id]
  have hPK : IsPLHomeomorphOn P.normalMap (K.space ×ˢ I) P.outer.neighborhood.space := by
    rw [hKs]
    exact P.normal_product
  have hPproper (p : (Fin 3 → ℝ) × ℝ) (hp : p ∈ K.space ×ˢ I) :
      P.normalMap p ∈ (boundaryComplex 3 D.carrier).space ↔ p.1 ∈ (boundaryComplex 2 K).space := by
    rw [hKb]
    exact P.normal_proper ⟨hKs.subset hp.1, hp.2⟩
  obtain ⟨T⟩ := ActualSurfaceProductCut.exists_actual_middle_cut D.carrier D.manifold K
    hKball.isCombinatorialManifoldWithBoundary hPK P.normal_subset hPproper
    (a := 1 / 4) (b := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨d₀, d₁, hd, ha, hb⟩ :=
    WalledArcEndpointComponents.exists_actual_early_components D B c₀ c₁ hc hγ₀ hγ₁
  have hE₀ : P.earlyNormal (0, 1 / 2) ∈ (connectedComponentComplex (boundaryComplex 2 D.early) d₀).space := by
    rw [P.early_middle (by norm_num), Q.early_zero]
    exact ha
  have hE₁ : P.earlyNormal (1, 1 / 2) ∈ (connectedComponentComplex (boundaryComplex 2 D.early) d₁).space := by
    rw [P.early_middle (by norm_num), Q.early_one]
    exact hb
  have hL₀ : P.lateNormal (0, 1 / 2) ∈ (connectedComponentComplex (boundaryComplex 2 D.late) c₀).space := by
    rw [P.late_middle (by norm_num)]
    exact hγ₀
  have hL₁ : P.lateNormal (1, 1 / 2) ∈ (connectedComponentComplex (boundaryComplex 2 D.late) c₁).space := by
    rw [P.late_middle (by norm_num)]
    exact hγ₁
  obtain ⟨E⟩ := SurfaceProperArcBandCut.exists_actual_cut D.early D.early_manifold
    D.early_connected P.early_product P.early_subset (fun _ hp => P.early_proper hp) d₀ d₁ hd hE₀ hE₁
  obtain ⟨L⟩ := SurfaceProperArcBandCut.exists_actual_cut D.late D.late_manifold
    D.late_connected P.late_product P.late_subset (fun _ hp => P.late_proper hp) c₀ c₁ hc hL₀ hL₁
  have hTspace : T.neighborhood.space = P.normalMap '' (Disk ×ˢ band) := by
    simpa only [hKs] using T.neighborhood_space
  have hTE : T.neighborhood.space ∩ D.early.space = SurfaceProperArcBandCut.neighborhood P.earlyNormal := by
    rw [hTspace]
    exact P.normalBand_inter_early SurfaceProperArcBandCut.band_subset_interval
  have hTL : T.neighborhood.space ∩ D.late.space = SurfaceProperArcBandCut.neighborhood P.lateNormal := by
    rw [hTspace]
    exact P.normalBand_inter_late SurfaceProperArcBandCut.band_subset_interval
  have hER : E.remainder.space ⊆ T.remainder.space := by
    rw [E.remainder_space, T.remainder_space]
    apply closure_mono
    rintro x ⟨hxE, hxBand⟩
    exact ⟨D.early_subset hxE, fun hxT => hxBand (hTE.subset ⟨hxT, hxE⟩)⟩
  have hLR : L.remainder.space ⊆ T.remainder.space := by
    rw [L.remainder_space, T.remainder_space]
    apply closure_mono
    rintro x ⟨hxL, hxBand⟩
    exact ⟨D.late_subset hxL, fun hxT => hxBand (hTL.subset ⟨hxT, hxL⟩)⟩
  have hESeam : T.neighborhood.space ∩ E.remainder.space = SurfaceProperArcBandCut.seam P.earlyNormal := by
    apply Subset.antisymm
    · rintro x ⟨hxT, hxE⟩
      exact E.seam_eq.subset ⟨hTE.subset ⟨hxT, E.remainder_subset hxE⟩, hxE⟩
    · intro x hx
      have hh := E.seam_eq.symm.subset hx
      exact ⟨(hTE.symm.subset hh.1).1, hh.2⟩
  have hLSeam : T.neighborhood.space ∩ L.remainder.space = SurfaceProperArcBandCut.seam P.lateNormal := by
    apply Subset.antisymm
    · rintro x ⟨hxT, hxL⟩
      exact L.seam_eq.subset ⟨hTL.subset ⟨hxT, L.remainder_subset hxL⟩, hxL⟩
    · intro x hx
      have hh := L.seam_eq.symm.subset hx
      exact ⟨(hTL.symm.subset hh.1).1, hh.2⟩
  have hseam := ActualSurfaceProductSeams.actual_seam_eq_end_faces
    hKball.isCombinatorialManifoldWithBoundary T hPK hPproper
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (3 / 4 : ℝ) ≤ 1)
      (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)
  have hSeam : T.neighborhood.space ∩ T.remainder.space = P.normalMap '' (Disk ×ˢ ends) := by
    simpa only [hKs] using hseam
  have hWall : T.neighborhood.space ∩ D.walls =
      D.wall '' ((P.end0 '' band) ×ˢ I) ∪ D.wall '' ((P.end1 '' band) ×ˢ I) := by
    rw [hTspace]
    exact P.normalBand_inter_walls SurfaceProperArcBandCut.band_subset_interval
  exact ⟨⟨K, hKfin, hKs, hKball, hKb, T, E, L, hER, hLR,
    D.disjoint_faces.mono E.remainder_subset L.remainder_subset,
    hTspace, hTE, hTL, hESeam, hLSeam, hSeam, hWall⟩⟩

end RauzyN4.WalledDiskQuarterCut
