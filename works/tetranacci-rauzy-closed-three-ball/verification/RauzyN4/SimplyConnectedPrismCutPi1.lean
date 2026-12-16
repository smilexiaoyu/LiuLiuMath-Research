import RauzyN4.AnnularActualClosedCutPi1DescentOfCut
import RauzyN4.CollaredSeamInjection

/-!
The actual prism-cut fundamental-group theorems for a simply connected
fiber.  For the spanning-disk branch the fiber is the actual interval.
Its fundamental groups are trivial, so all required seam injections
are proved here.  The remaining hypotheses are actual products,
literal cut connectedness, and the original whole-space map.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.SimplyConnectedPrismCutPi1

open AnnularPrismClosedCut

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

universe u v

/-- The concrete fiber used by the disk branch has this instance
without an additional geometric or group assumption. -/
theorem interval_simplyConnectedSpace : SimplyConnectedSpace unitInterval := by
  letI : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, le_rfl, zero_le_one⟩
  infer_instance

/-- The actual quarter-cut inclusion is injective because both
actual seam maps have simply connected domain. -/
theorem cut_inclusion_injective
    {C : Type v} {X : Type u} [TopologicalSpace C] [TopologicalSpace X]
    [CompactSpace C] [PathConnectedSpace C] [SimplyConnectedSpace C] [T2Space X]
    {W : Set X} (e : (C × unitInterval) ≃ₜ W) (a0 : C)
    {R : Set X} (hR : IsClosed R)
    (hcut : IsPathConnected (band e (1 / 4) (3 / 4))ᶜ)
    (hcover : R ∪ W = univ)
    (hends : ∀ p : C × unitInterval, (e p : X) ∈ R ↔ p.2 = 0 ∨ p.2 = 1) :
    ∀ x : ↥((band e (1 / 4) (3 / 4))ᶜ),
      Function.Injective (FundamentalGroup.map
        (subsetToAmbient ((band e (1 / 4) (3 / 4))ᶜ)) x) := by
  apply CollaredSeamInjection.closed_cut_inclusion_injective_of_cut_seams_and_connected_cut
    e a0 hR hcut hcover hends
  intro i a p q _
  exact Subsingleton.elim p q

/-- Exact products on both sides produce the same restricted-map
isomorphism.  The detector is supplied by simple connectedness of the
actual fiber, rather than by any additional group hypothesis. -/
theorem cut_map_bijective
    {C Z : Type v} {X Y : Type u}
    [TopologicalSpace C] [TopologicalSpace Z] [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace C] [PathConnectedSpace C] [SimplyConnectedSpace C]
    [T2Space X] [T2Space Y]
    {A : Set Z} (κ : (C × unitInterval) ≃ₜ A) (sourceRim : unitInterval)
    {WS : Set X} {WT : Set Y}
    (es : (C × unitInterval) ≃ₜ WS) (et : (A × unitInterval) ≃ₜ WT)
    (a0 : C) (f : C(X, Y))
    {RS : Set X} {RT : Set Y}
    (hRS : IsClosed RS)
    (hRScut : IsPathConnected (band es (1 / 4) (3 / 4))ᶜ)
    (hRScover : RS ∪ WS = univ)
    (hRSends : ∀ p : C × unitInterval, (es p : X) ∈ RS ↔ p.2 = 0 ∨ p.2 = 1)
    (hRT : IsClosed RT)
    (hRTcut : IsPathConnected (band et (1 / 4) (3 / 4))ᶜ)
    (hRTcover : RT ∪ WT = univ)
    (hRTends : ∀ p : A × unitInterval, (et p : Y) ∈ RT ↔ p.2 = 0 ∨ p.2 = 1)
    (htrace : f ⁻¹' WT = WS)
    (hcomm : ∀ p : C × unitInterval,
      f (es p) = (et (κ (p.1, sourceRim), p.2) : Y))
    (hwhole : Function.Bijective (FundamentalGroup.map f
      (AnnularPrismHalfCollars.seam es (false, a0)))) :
    ∀ x : ↥((band es (1 / 4) (3 / 4))ᶜ),
      Function.Bijective (FundamentalGroup.map
        (AnnularVanKampen.restrictMap f
          (band es (1 / 4) (3 / 4))ᶜ (band et (1 / 4) (3 / 4))ᶜ
          (AnnularPrismMapGeometry.mapsTo_cut es et f
            (AnnularPrismFiberHomotopy.markedLevel κ sourceRim)
            htrace hcomm (1 / 4) (3 / 4))) x) := by
  apply AnnularActualClosedCutPi1Descent.closed_cut_pi1_bijective_of_actual_products_of_cut_connected
    κ sourceRim sourceRim (⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩ : unitInterval)
    es et a0 f hRS hRScut hRScover hRSends
    hRT hRTcut hRTcover hRTends htrace hcomm
  · intro c p q _
    exact Subsingleton.elim p q
  · exact hwhole

end RauzyN4.SimplyConnectedPrismCutPi1
