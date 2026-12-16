import RauzyN4.AnnularActualPrismCover
import RauzyN4.AnnularPrismBandHomotopy
import RauzyN4.AnnularTwoComponentEdges

/-!
The right HNN edge maps of the actual product-neighborhood cover are
isomorphisms.  Both actual components are the full half-bands and the
right open set is the full interior band.  Their literal inclusions
are paid by the explicit band homotopies, and the actual bridge only
conjugates these maps.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology

namespace RauzyN4.AnnularActualPrismRightEdges

open AnnularPrismClosedCut

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
  {W : Set X} (e : (A × unitInterval) ≃ₜ W)

/-- Set equalities suffice to transport the literal inclusion, including
its actual basepoint, without introducing any chosen equivalence. -/
theorem inclusion_bijective_of_actual_band_sets
    {S T : Set X} {a b c d : ℝ}
    (hS : S = band e a b) (hT : T = band e c d) (hST : S ⊆ T)
    (hc : 0 ≤ c) (hd : d ≤ 1) (hca : c ≤ a) (hbd : b ≤ d) (hab : a < b)
    (x : S) :
    Function.Bijective (FundamentalGroup.map
      (⟨Set.inclusion hST, continuous_inclusion hST⟩ : C(S, T)) x) := by
  subst S
  subst T
  exact AnnularPrismBandHomotopy.fundamentalGroup_inclusion_bijective e
    hc hd hca hbd hab x

theorem right_edge_bijective_of_actual_band_sets
    (D : AnnularTwoComponentCover.Data X)
    (hV : D.V = band e 0 1)
    (hcomponent : ∀ i, D.component i =
      band e (AnnularPrismHalfCollars.lower i) (AnnularPrismHalfCollars.upper i))
    (pV : Path (D.pointV false) (D.pointV true)) (i : Bool) :
    Function.Bijective (D.rightEdgeMap pV i) := by
  apply D.right_edge_bijective_of_component_inclusion pV i
  cases i with
  | false =>
      exact inclusion_bijective_of_actual_band_sets e (hcomponent false) hV
        (D.component_subset_V false) (by norm_num) (by norm_num)
        (by norm_num [AnnularPrismHalfCollars.lower])
        (by norm_num [AnnularPrismHalfCollars.upper])
        (by norm_num [AnnularPrismHalfCollars.lower, AnnularPrismHalfCollars.upper])
        (D.point false)
  | true =>
      exact inclusion_bijective_of_actual_band_sets e (hcomponent true) hV
        (D.component_subset_V true) (by norm_num) (by norm_num)
        (by norm_num [AnnularPrismHalfCollars.lower])
        (by norm_num [AnnularPrismHalfCollars.upper])
        (by norm_num [AnnularPrismHalfCollars.lower, AnnularPrismHalfCollars.upper])
        (D.point true)

/-- The actual cover and all its right edge isomorphisms are produced
from the same original product neighborhood and original remainder. -/
theorem exists_actual_cover_with_right_edge_bijections
    [CompactSpace A] [PathConnectedSpace A] [T2Space X]
    (a0 : A) {C : Set X} (hC : IsClosed C) (hCpath : IsPathConnected C)
    (hcover : C ∪ W = univ)
    (hends : ∀ p : A × unitInterval, (e p : X) ∈ C ↔ p.2 = 0 ∨ p.2 = 1) :
    ∃ d : AnnularCollaredClosedCover.Data
      (AnnularPrismHalfCollars.collar e hC hcover hends)
      a0 (band e (1 / 4) (3 / 4))ᶜ (closedBand e (1 / 4) (3 / 4)),
      d.cover.U = (level e (1 / 2))ᶜ ∧ d.cover.V = band e 0 1 ∧
      (∀ i, d.cover.component i =
        band e (AnnularPrismHalfCollars.lower i) (AnnularPrismHalfCollars.upper i)) ∧
      ∀ (pV : Path (d.cover.pointV false) (d.cover.pointV true)) (i : Bool),
        Function.Bijective (d.cover.rightEdgeMap pV i) := by
  obtain ⟨d, hU, hV, hcomponent⟩ :=
    AnnularActualPrismCover.exists_actual_two_component_cover e a0 hC hCpath hcover hends
  refine ⟨d, hU, hV, hcomponent, ?_⟩
  intro pV i
  exact right_edge_bijective_of_actual_band_sets e d.cover hV hcomponent pV i

end RauzyN4.AnnularActualPrismRightEdges
