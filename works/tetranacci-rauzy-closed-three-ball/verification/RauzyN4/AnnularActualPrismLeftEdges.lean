import RauzyN4.AnnularPrismBandMaps
import RauzyN4.AnnularPrismFiberHomotopy
import RauzyN4.AnnularTwoComponentEdges
import RauzyN4.AnnularPrismHalfCollars

/-!
A detected actual marked core circle pays both actual HNN left edge
injections.  The marked rim is a homotopy equivalence onto the actual
annulus fiber.  Actual product homotopies carry its detector throughout
each actual overlap band, and composition with ambient inclusion pays
the cut-side edge injection.  No injection of a cut piece into the whole
space, and no edge-group injection, is assumed.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.AnnularActualPrismLeftEdges

open AnnularPrismClosedCut AnnularTwoComponentCover

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- A detector on an actual homotopy-equivalent source detects the
whole actual domain.  The actual inverse homotopy supplies all basepoint
tracks; no equality of the chosen basepoints is imposed. -/
theorem map_injective_of_precomp_homotopyEquiv
    {C A Y : Type*} [TopologicalSpace C] [TopologicalSpace A] [TopologicalSpace Y]
    (e : C ≃ₕ A) (f : C(A, Y))
    (hdet : ∀ c : C, Function.Injective (FundamentalGroup.map (f.comp e.toFun) c)) :
    ∀ a : A, Function.Injective (FundamentalGroup.map f a) := by
  intro a
  let r := e.invFun
  have hr := fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv e.symm a (r a) rfl
  change Function.Bijective (FundamentalGroup.mapOfEq r rfl) at hr
  have hmaps : FundamentalGroup.mapOfEq r rfl = FundamentalGroup.map r a := by
    apply MonoidHom.ext
    intro p
    simp only [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
    rfl
  rw [hmaps] at hr
  have hcomp : Function.Injective
      (FundamentalGroup.map ((f.comp e.toFun).comp r) a) := by
    intro p q hpq
    apply hr.1
    apply hdet (r a)
    change Path.Homotopic.Quotient.map
        (Path.Homotopic.Quotient.map p r) (f.comp e.toFun) =
      Path.Homotopic.Quotient.map
        (Path.Homotopic.Quotient.map q r) (f.comp e.toFun)
    rw [← Path.Homotopic.Quotient.map_comp, ← Path.Homotopic.Quotient.map_comp]
    exact hpq
  have hhom : f.Homotopic ((f.comp e.toFun).comp r) :=
    (ContinuousMap.Homotopic.refl f).comp e.right_inv.symm
  obtain ⟨H⟩ := hhom
  exact AnnularPrismBandMaps.map_injective_of_homotopy H a hcomp

section Bands

variable {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
  {W : Set X} (e : (A × unitInterval) ≃ₜ W)

/-- This is the literal inclusion of the actual component carrier,
not an independently parameterized replacement. -/
theorem ambient_injective_of_actual_band_set
    {S : Set X} {a b : ℝ} (hS : S = band e a b)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) (t : unitInterval)
    (hdet : ∀ a : A, Function.Injective
      (FundamentalGroup.map (AnnularPrismBandMaps.levelMap e t) a))
    (x : S) :
    Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X)) x) := by
  subst S
  exact AnnularPrismBandMaps.ambient_injective_of_level_injective e ha hb hab t x
    (hdet (AnnularPrismBandHomotopy.projection e a b x))

theorem left_edges_injective_of_actual_level
    (D : Data X)
    (hD : ∀ i, D.component i =
      band e (AnnularPrismHalfCollars.lower i) (AnnularPrismHalfCollars.upper i))
    (t : unitInterval)
    (hdet : ∀ a : A, Function.Injective
      (FundamentalGroup.map (AnnularPrismBandMaps.levelMap e t) a))
    (pU : Path (D.pointU false) (D.pointU true)) (i : Bool) :
    Function.Injective (D.leftEdgeMap pU i) := by
  apply D.left_edge_injective_of_component_inclusion pU i
  cases i with
  | false =>
      exact ambient_injective_of_actual_band_set e (hD false)
        (by norm_num [AnnularPrismHalfCollars.lower])
        (by norm_num [AnnularPrismHalfCollars.upper])
        (by norm_num [AnnularPrismHalfCollars.lower, AnnularPrismHalfCollars.upper])
        t hdet (D.point false)
  | true =>
      exact ambient_injective_of_actual_band_set e (hD true)
        (by norm_num [AnnularPrismHalfCollars.lower])
        (by norm_num [AnnularPrismHalfCollars.upper])
        (by norm_num [AnnularPrismHalfCollars.lower, AnnularPrismHalfCollars.upper])
        t hdet (D.point true)

end Bands

/-- A detected original marked rim, carried into the whole space at an
actual product level, supplies every actual left edge injection. -/
theorem left_edges_injective_of_actual_marked_core
    {C Z X : Type*} [TopologicalSpace C] [TopologicalSpace Z] [TopologicalSpace X]
    {A : Set Z} (κ : (C × unitInterval) ≃ₜ A) (s : unitInterval)
    {W : Set X} (e : (A × unitInterval) ≃ₜ W) (t : unitInterval)
    (hdet : ∀ c : C, Function.Injective (FundamentalGroup.map
      ((AnnularPrismBandMaps.levelMap e t).comp
        (AnnularPrismFiberHomotopy.markedLevel κ s)) c))
    (D : Data X)
    (hD : ∀ i, D.component i =
      band e (AnnularPrismHalfCollars.lower i) (AnnularPrismHalfCollars.upper i))
    (pU : Path (D.pointU false) (D.pointU true)) (i : Bool) :
    Function.Injective (D.leftEdgeMap pU i) := by
  apply left_edges_injective_of_actual_level e D hD t _ pU i
  exact map_injective_of_precomp_homotopyEquiv
    (AnnularPrismFiberHomotopy.markedLevelHomotopyEquiv κ s)
    (AnnularPrismBandMaps.levelMap e t) hdet

end RauzyN4.AnnularActualPrismLeftEdges
