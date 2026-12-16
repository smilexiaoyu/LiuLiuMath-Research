import RauzyN4.AnnularActualPrismRightEdges
import RauzyN4.AnnularActualPrismLeftEdges
import RauzyN4.AnnularActualPrismComponentMaps
import RauzyN4.AnnularTwoComponentDescent

/-!
Actual nonseparating closed-cut fundamental-group descent.

Starting with the same original map and actual product neighborhoods,
this module constructs both actual two-component covers, their right
edge isomorphisms, their component isomorphisms, and the target left
edge injections supplied by an actual detected marked core.  Actual
HNN naturality then gives the open cut-side isomorphism.  The literal
inverses of the actual neighborhood equivalences transfer it to the
original closed cuts, at every actual basepoint.

No cut fundamental-group isomorphism, edge injection, component
isomorphism, chosen open cover, or HNN identification is an input.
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

private theorem mapOfEq_rfl {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]
    (f : C(S, T)) (x : S) :
    FundamentalGroup.mapOfEq f (rfl : f x = f x) = FundamentalGroup.map f x := by
  apply MonoidHom.ext
  intro p
  simp only [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
  rfl

private theorem map_comp_eq {S T U : Type*}
    [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace U]
    (f : C(S, T)) (g : C(T, U)) (x : S) :
    (FundamentalGroup.map g (f x)).comp (FundamentalGroup.map f x) =
      FundamentalGroup.map (g.comp f) x := by
  apply MonoidHom.ext
  intro p
  change Path.Homotopic.Quotient.map
      (Path.Homotopic.Quotient.map p f) g = Path.Homotopic.Quotient.map p (g.comp f)
  rw [← Path.Homotopic.Quotient.map_comp]

/-- The actual path between basepoints transports bijectivity of the
same original continuous map. -/
theorem map_bijective_at_joined_point
    {S T : Type u} [TopologicalSpace S] [TopologicalSpace T]
    (f : C(S, T)) {x y : S} (p : Path x y)
    (hx : Function.Bijective (FundamentalGroup.map f x)) :
    Function.Bijective (FundamentalGroup.map f y) := by
  let α := fundamentalGroupChangeBasepoint p
  let β := fundamentalGroupChangeBasepoint (p.map f.continuous)
  constructor
  · intro a b hab
    apply α.injective
    apply hx.1
    rw [← fundamentalGroupChangeBasepoint_map f p a,
      ← fundamentalGroupChangeBasepoint_map f p b]
    exact congrArg β hab
  · intro b
    obtain ⟨a, ha⟩ := hx.2 (β b)
    refine ⟨α.symm a, β.injective ?_⟩
    rw [fundamentalGroupChangeBasepoint_map]
    change FundamentalGroup.map f x (α (α.symm a)) = β b
    rw [α.apply_symm_apply, ha]

/-- Actual neighborhood equivalences whose inverse is pointwise the
original inclusion transfer the isomorphism to the literal closed
pieces.  The original restricted map is retained exactly. -/
theorem closed_restriction_bijective_of_actual_neighborhoods
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {P U : Set X} {Q V : Set Y}
    (hfP : MapsTo f P Q) (hfU : MapsTo f U V)
    (eP : U ≃ₕ P) (eQ : V ≃ₕ Q)
    (hP : ∀ x : P, (eP.invFun x : X) = (x : X))
    (hQ : ∀ x : Q, (eQ.invFun x : Y) = (x : Y))
    (hopen : ∀ x : U, Function.Bijective
      (FundamentalGroup.map (AnnularVanKampen.restrictMap f U V hfU) x)) :
    ∀ x : P, Function.Bijective
      (FundamentalGroup.map (AnnularVanKampen.restrictMap f P Q hfP) x) := by
  let fP := AnnularVanKampen.restrictMap f P Q hfP
  let fU := AnnularVanKampen.restrictMap f U V hfU
  have hcomm : fU.comp eP.invFun = eQ.invFun.comp fP := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    change f (eP.invFun x : X) = (eQ.invFun (fP x) : Y)
    rw [hP x, hQ (fP x)]
    rfl
  intro x
  have hsource := fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv
    eP.symm x (eP.invFun x) rfl
  have htarget := fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv
    eQ.symm (fP x) (eQ.invFun (fP x)) rfl
  change Function.Bijective (FundamentalGroup.mapOfEq eP.invFun rfl) at hsource
  change Function.Bijective (FundamentalGroup.mapOfEq eQ.invFun rfl) at htarget
  rw [mapOfEq_rfl] at hsource htarget
  have hcomp := (hopen (eP.invFun x)).comp hsource
  change Function.Bijective
    ((FundamentalGroup.map fU (eP.invFun x)).comp
      (FundamentalGroup.map eP.invFun x)) at hcomp
  rw [map_comp_eq] at hcomp
  have hcomp := Eq.mp
    (congrArg (fun m : C(P, V) =>
      Function.Bijective (FundamentalGroup.map m x)) hcomm) hcomp
  rw [← map_comp_eq] at hcomp
  constructor
  · intro a b hab
    apply hcomp.1
    exact congrArg (FundamentalGroup.map eQ.invFun (fP x)) hab
  · intro b
    obtain ⟨a, ha⟩ := hcomp.2 (FundamentalGroup.map eQ.invFun (fP x) b)
    exact ⟨a, htarget.1 ha⟩

/-- The complete actual nonseparating-cut consumer.  The source fiber
is the specified marked rim of the actual annulus fiber.  A different
marked rim may carry the original detector.  The two closed cut sides
are the literal complements of the same quarter-to-three-quarter
bands throughout the proof. -/
theorem closed_cut_pi1_bijective_of_actual_products
    {C Z : Type v} {X Y : Type u}
    [TopologicalSpace C] [TopologicalSpace Z] [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace C] [PathConnectedSpace C] [T2Space X] [T2Space Y]
    {A : Set Z} (κ : (C × unitInterval) ≃ₜ A)
    (sourceRim detectorRim coreTime : unitInterval)
    {WS : Set X} {WT : Set Y}
    (es : (C × unitInterval) ≃ₜ WS) (et : (A × unitInterval) ≃ₜ WT)
    (a0 : C) (f : C(X, Y))
    {CS : Set X} {CT : Set Y}
    (hCS : IsClosed CS) (hCSpath : IsPathConnected CS) (hCScover : CS ∪ WS = univ)
    (hCSends : ∀ p : C × unitInterval, (es p : X) ∈ CS ↔ p.2 = 0 ∨ p.2 = 1)
    (hCT : IsClosed CT) (hCTpath : IsPathConnected CT) (hCTcover : CT ∪ WT = univ)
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
    AnnularActualPrismCover.exists_actual_two_component_cover
      es a0 hCS hCSpath hCScover hCSends
  obtain ⟨dT, hUT, hVT, hcomponentsT⟩ :=
    AnnularActualPrismCover.exists_actual_two_component_cover
      et (κ (a0, sourceRim)) hCT hCTpath hCTcover hCTends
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
