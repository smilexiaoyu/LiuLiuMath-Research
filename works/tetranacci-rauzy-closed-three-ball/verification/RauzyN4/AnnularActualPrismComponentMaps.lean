import RauzyN4.AnnularPrismBandMaps
import RauzyN4.AnnularPrismFiberHomotopy
import RauzyN4.AnnularTwoComponentMap
import RauzyN4.AnnularPrismHalfCollars

/-!
The component homomorphisms in the actual two-component HNN diagram
are isomorphisms for the actual boundary-product trace.  The source
fiber is the marked rim of the actual target annulus.  Its homotopy
equivalence, the actual band maps, and all basepoint transports are
constructed internally.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology

namespace RauzyN4.AnnularActualPrismComponentMaps

open AnnularPrismClosedCut AnnularTwoComponentCover

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

universe u v w

section General

variable {A B : Type v} {X Y : Type u}
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
  {WS : Set X} {WT : Set Y}
  (es : (A × unitInterval) ≃ₜ WS) (et : (B × unitInterval) ≃ₜ WT)
  (f : C(X, Y)) (j : C(A, B))
  (htrace : f ⁻¹' WT = WS)
  (hcomm : ∀ p : A × unitInterval, f (es p) = (et (j p.1, p.2) : Y))

include htrace hcomm

/-- Literal restrictions are transported by set equality, with no
independently selected homeomorphism of the overlap components. -/
theorem restriction_bijective_of_band_sets
    (hj : ∀ a : A, Function.Bijective (FundamentalGroup.map j a))
    {S : Set X} {T : Set Y} {a b : ℝ}
    (hS : S = band es a b) (hT : T = band et a b) (hf : MapsTo f S T)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) (x : S) :
    Function.Bijective (FundamentalGroup.map
      (AnnularVanKampen.restrictMap f S T hf) x) := by
  subst S
  subst T
  exact AnnularPrismBandMaps.all_band_maps_bijective_of_fiber_bijective
    es et f j htrace hcomm hj ha hb hab x

theorem componentMap_bijective_of_actual_band_sets
    (hj : ∀ a : A, Function.Bijective (FundamentalGroup.map j a))
    (D : Data X) (E : Data Y)
    (hD : ∀ i, D.component i =
      band es (AnnularPrismHalfCollars.lower i) (AnnularPrismHalfCollars.upper i))
    (hE : ∀ i, E.component i =
      band et (AnnularPrismHalfCollars.lower i) (AnnularPrismHalfCollars.upper i))
    (hfC : ∀ i, MapsTo f (D.component i) (E.component i)) (i : Bool) :
    Function.Bijective (CoverMap.componentMap D E f hfC i) := by
  cases i with
  | false =>
      exact restriction_bijective_of_band_sets es et f j htrace hcomm hj
        (hD false) (hE false) (hfC false)
        (by norm_num [AnnularPrismHalfCollars.lower])
        (by norm_num [AnnularPrismHalfCollars.upper])
        (by norm_num [AnnularPrismHalfCollars.lower, AnnularPrismHalfCollars.upper])
        (D.point false)
  | true =>
      exact restriction_bijective_of_band_sets es et f j htrace hcomm hj
        (hD true) (hE true) (hfC true)
        (by norm_num [AnnularPrismHalfCollars.lower])
        (by norm_num [AnnularPrismHalfCollars.upper])
        (by norm_num [AnnularPrismHalfCollars.lower, AnnularPrismHalfCollars.upper])
        (D.point true)

end General

/-- In an actual boundary annulus product trace, no component-group
isomorphism or fiber-group isomorphism remains as an input. -/
theorem componentMap_bijective_of_actual_marked_annulus
    {C Z : Type v} {X Y : Type u}
    [TopologicalSpace C] [TopologicalSpace Z] [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set Z} (κ : (C × unitInterval) ≃ₜ A) (s : unitInterval)
    {WS : Set X} {WT : Set Y}
    (es : (C × unitInterval) ≃ₜ WS) (et : (A × unitInterval) ≃ₜ WT)
    (f : C(X, Y))
    (htrace : f ⁻¹' WT = WS)
    (hcomm : ∀ p : C × unitInterval, f (es p) = (et (κ (p.1, s), p.2) : Y))
    (D : Data X) (E : Data Y)
    (hD : ∀ i, D.component i =
      band es (AnnularPrismHalfCollars.lower i) (AnnularPrismHalfCollars.upper i))
    (hE : ∀ i, E.component i =
      band et (AnnularPrismHalfCollars.lower i) (AnnularPrismHalfCollars.upper i))
    (hfC : ∀ i, MapsTo f (D.component i) (E.component i)) (i : Bool) :
    Function.Bijective (CoverMap.componentMap D E f hfC i) := by
  exact componentMap_bijective_of_actual_band_sets es et f
    (AnnularPrismFiberHomotopy.markedLevel κ s) htrace hcomm
    (AnnularPrismFiberHomotopy.fundamentalGroup_markedLevel_bijective κ s)
    D E hD hE hfC i

end RauzyN4.AnnularActualPrismComponentMaps
