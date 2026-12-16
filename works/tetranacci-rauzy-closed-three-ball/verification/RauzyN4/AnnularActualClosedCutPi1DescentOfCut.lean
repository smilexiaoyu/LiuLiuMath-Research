import RauzyN4.AnnularActualClosedCutPi1Descent
import RauzyN4.NonseparatingPrismCover

/-!
The actual closed-cut fundamental-group descent uses connectedness of
those same quarter cuts directly.  No connectedness of an auxiliary
outer remainder is required.  Both actual collars, open covers, HNN
maps and literal closed-side equivalences are still constructed.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.AnnularActualClosedCutPi1Descent

open AnnularPrismClosedCut AnnularTwoComponentCover

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

universe u v

/-- The same actual quarter-cut carriers whose connectedness is
supplied are exactly the carriers in the conclusion. -/
theorem closed_cut_pi1_bijective_of_actual_products_of_cut_connected
    {C Z : Type v} {X Y : Type u}
    [TopologicalSpace C] [TopologicalSpace Z] [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace C] [PathConnectedSpace C] [T2Space X] [T2Space Y]
    {A : Set Z} (κ : (C × unitInterval) ≃ₜ A)
    (sourceRim detectorRim coreTime : unitInterval)
    {WS : Set X} {WT : Set Y}
    (es : (C × unitInterval) ≃ₜ WS) (et : (A × unitInterval) ≃ₜ WT)
    (a0 : C) (f : C(X, Y))
    {CS : Set X} {CT : Set Y}
    (hCS : IsClosed CS)
    (hCScut : IsPathConnected (band es (1 / 4) (3 / 4))ᶜ)
    (hCScover : CS ∪ WS = univ)
    (hCSends : ∀ p : C × unitInterval, (es p : X) ∈ CS ↔ p.2 = 0 ∨ p.2 = 1)
    (hCT : IsClosed CT)
    (hCTcut : IsPathConnected (band et (1 / 4) (3 / 4))ᶜ)
    (hCTcover : CT ∪ WT = univ)
    (hCTends : ∀ p : A × unitInterval, (et p : Y) ∈ CT ↔ p.2 = 0 ∨ p.2 = 1)
    (htrace : f ⁻¹' WT = WS)
    (hcomm : ∀ p : C × unitInterval,
      f (es p) = (et (κ (p.1, sourceRim), p.2) : Y))
    (hdet : ∀ c : C, Function.Injective (FundamentalGroup.map
      ((AnnularPrismBandMaps.levelMap et coreTime).comp
        (AnnularPrismFiberHomotopy.markedLevel κ detectorRim)) c))
    (hwhole : Function.Bijective (FundamentalGroup.map f
      (AnnularPrismHalfCollars.seam es (false, a0)))) :
    ∀ x : ↥((band es (1 / 4) (3 / 4))ᶜ),
      Function.Bijective (FundamentalGroup.map
        (AnnularVanKampen.restrictMap f
          (band es (1 / 4) (3 / 4))ᶜ (band et (1 / 4) (3 / 4))ᶜ
          (AnnularPrismMapGeometry.mapsTo_cut es et f
            (AnnularPrismFiberHomotopy.markedLevel κ sourceRim)
            htrace hcomm (1 / 4) (3 / 4))) x) := by
  letI : CompactSpace A := ⟨by
    simpa only [Set.range_eq_univ.mpr κ.surjective] using isCompact_range κ.continuous⟩
  letI : PathConnectedSpace unitInterval :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, le_rfl, zero_le_one⟩)
  letI : PathConnectedSpace A := κ.surjective.pathConnectedSpace κ.continuous
  let j := AnnularPrismFiberHomotopy.markedLevel κ sourceRim
  obtain ⟨dS, hUS, hVS, hcomponentsS⟩ :=
    NonseparatingPrismCover.exists_actual_cover_of_cut_connected
      es a0 hCS hCScut hCScover hCSends
  obtain ⟨dT, hUT, hVT, hcomponentsT⟩ :=
    NonseparatingPrismCover.exists_actual_cover_of_cut_connected
      et (κ (a0, sourceRim)) hCT hCTcut hCTcover hCTends
  let D := dS.cover
  let E := dT.cover
  have hfU : MapsTo f D.U E.U := by
    change MapsTo f dS.cover.U dT.cover.U
    rw [hUS, hUT]
    exact AnnularPrismMapGeometry.mapsTo_core_complement es et f j htrace hcomm (1 / 2)
  have hfV : MapsTo f D.V E.V := by
    change MapsTo f dS.cover.V dT.cover.V
    rw [hVS, hVT]
    exact AnnularPrismMapGeometry.mapsTo_band es et f j htrace hcomm 0 1
  have hfC : ∀ i, MapsTo f (D.component i) (E.component i) := by
    intro i
    change MapsTo f (dS.cover.component i) (dT.cover.component i)
    rw [hcomponentsS i, hcomponentsT i]
    exact AnnularPrismMapGeometry.mapsTo_band es et f j htrace hcomm _ _
  letI := D.connectedU
  letI := D.connectedV
  let pU := PathConnectedSpace.somePath (D.pointU false) (D.pointU true)
  let pV := PathConnectedSpace.somePath (D.pointV false) (D.pointV true)
  have hleft : ∀ i, Function.Injective ((CoverMap.targetData D E f hfC).leftEdgeMap
      (CoverMap.leftPath D E f hfU hfC pU) i) := by
    intro i
    exact AnnularActualPrismLeftEdges.left_edges_injective_of_actual_marked_core
      κ detectorRim et coreTime hdet (CoverMap.targetData D E f hfC)
      hcomponentsT (CoverMap.leftPath D E f hfU hfC pU) i
  have hrightS : ∀ i, Function.Bijective (D.rightEdgeMap pV i) := by
    intro i
    exact AnnularActualPrismRightEdges.right_edge_bijective_of_actual_band_sets
      es D hVS hcomponentsS pV i
  have hrightT : ∀ i, Function.Bijective ((CoverMap.targetData D E f hfC).rightEdgeMap
      (CoverMap.rightPath D E f hfV hfC pV) i) := by
    intro i
    exact AnnularActualPrismRightEdges.right_edge_bijective_of_actual_band_sets
      et (CoverMap.targetData D E f hfC) hVT hcomponentsT
      (CoverMap.rightPath D E f hfV hfC pV) i
  have hcomponents : ∀ i, Function.Bijective (CoverMap.componentMap D E f hfC i) := by
    intro i
    exact AnnularActualPrismComponentMaps.componentMap_bijective_of_actual_marked_annulus
      κ sourceRim es et f htrace hcomm D E hcomponentsS hcomponentsT hfC i
  have hwholeD : Function.Bijective (FundamentalGroup.map f (D.point false : X)) := by
    change Function.Bijective (FundamentalGroup.map f (dS.cover.point false : X))
    rw [dS.point_value false]
    exact hwhole
  have hopenBase := CoverMap.bijective_left_map_of_actual_two_component_covers
    D E f hfU hfV hfC pU pV hleft hrightS hrightT hcomponents hwholeD
  have hopen : ∀ x : D.U, Function.Bijective
      (FundamentalGroup.map (AnnularVanKampen.restrictMap f D.U E.U hfU) x) := by
    intro x
    exact map_bijective_at_joined_point
      (AnnularVanKampen.restrictMap f D.U E.U hfU)
      (PathConnectedSpace.somePath (D.pointU false) x) hopenBase
  exact closed_restriction_bijective_of_actual_neighborhoods f
    (AnnularPrismMapGeometry.mapsTo_cut es et f j htrace hcomm (1 / 4) (3 / 4)) hfU
    dS.left_equiv dT.left_equiv dS.left_equiv_inverse dT.left_equiv_inverse hopen


end RauzyN4.AnnularActualClosedCutPi1Descent
