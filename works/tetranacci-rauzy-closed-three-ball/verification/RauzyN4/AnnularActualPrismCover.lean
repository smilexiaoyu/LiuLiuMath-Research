import RauzyN4.AnnularPrismHalfCollars
import RauzyN4.AnnularPrismCutConnectedness
import RauzyN4.AnnularCollaredClosedCover
import RauzyN4.AnnularCollarComponentUniqueness

/-!
An actual product neighborhood gives the full two-component open cover.
The left open set is exactly the complement of the original middle
core, not an unspecified smaller neighborhood.  The right open set is
the entire interior product band.  The actual middle closed band and
literal complementary cut retain the homotopy equivalences constructed
by AnnularCollaredClosedCover.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology
open RauzyN4.TerminalCollarPrimitives

namespace RauzyN4.AnnularActualPrismCover

open AnnularPrismClosedCut

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
  {W : Set X} (e : (A × unitInterval) ≃ₜ W)

theorem complement_midpoint_identity :
    (closedBand e (1 / 4) (3 / 4))ᶜ ∪
      (band e 0 (1 / 2) ∪ band e (1 / 2) 1) = (level e (1 / 2))ᶜ := by
  ext x
  constructor
  · rintro (hx | hx | hx) hm
    · obtain ⟨p, hp, rfl⟩ := hm
      change (p.2 : ℝ) = 1 / 2 at hp
      exact hx ((mem_closedBand e (1 / 4) (3 / 4) p).mpr (by rw [hp]; norm_num))
    · obtain ⟨p, hp, rfl⟩ := hx
      have ht := (mem_level e (1 / 2) p).mp hm
      exact (ne_of_lt hp.2) ht
    · obtain ⟨p, hp, rfl⟩ := hx
      have ht := (mem_level e (1 / 2) p).mp hm
      exact (ne_of_gt hp.1) ht
  · intro hx
    by_cases hQ : x ∈ closedBand e (1 / 4) (3 / 4)
    · right
      obtain ⟨p, hp, rfl⟩ := hQ
      have ht : (p.2 : ℝ) ≠ 1 / 2 := fun ht => hx ((mem_level e (1 / 2) p).mpr ht)
      rcases lt_or_gt_of_ne ht with ht | ht
      · exact Or.inl ((mem_band e 0 (1 / 2) p).mpr ⟨by linarith [hp.1], ht⟩)
      · exact Or.inr ((mem_band e (1 / 2) 1 p).mpr ⟨ht, by linarith [hp.2]⟩)
    · exact Or.inl hQ

theorem interior_product_identity :
    band e (1 / 4) (3 / 4) ∪
      (band e 0 (1 / 2) ∪ band e (1 / 2) 1) = band e 0 1 := by
  ext x
  constructor
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact (mem_band e 0 1 p).mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩
    · exact (mem_band e 0 1 p).mpr ⟨hp.1, by linarith [hp.2]⟩
    · exact (mem_band e 0 1 p).mpr ⟨by linarith [hp.1], hp.2⟩
  · rintro ⟨p, hp, rfl⟩
    rcases lt_trichotomy (p.2 : ℝ) (1 / 2) with ht | ht | ht
    · exact Or.inr (Or.inl ((mem_band e 0 (1 / 2) p).mpr ⟨hp.1, ht⟩))
    · exact Or.inl ((mem_band e (1 / 4) (3 / 4) p).mpr (by rw [ht]; norm_num))
    · exact Or.inr (Or.inr ((mem_band e (1 / 2) 1 p).mpr ⟨ht, hp.2⟩))

private theorem reverse_range {B Y : Type*} [TopologicalSpace B] [TopologicalSpace Y]
    {f : B → Y} (c : ThreeManifold.TwoSidedCollar f) : c.reverse.range = c.range := by
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨(p.1, -p.2), rfl⟩
  · rintro ⟨p, rfl⟩
    refine ⟨(p.1, -p.2), ?_⟩
    change c.toFun (p.1, - -p.2) = c.toFun p
    simp only [neg_neg]

/-- Every open set, component, collar, and closed-side equivalence is
produced from the same actual full product and the actual remainder.
The exact left-set equality is the input needed by the early separating
circle obstruction. -/
theorem exists_actual_two_component_cover [CompactSpace A] [PathConnectedSpace A]
    [T2Space X] (a0 : A) {C : Set X} (hC : IsClosed C) (hCpath : IsPathConnected C)
    (hcover : C ∪ W = univ)
    (hends : ∀ p : A × unitInterval, (e p : X) ∈ C ↔ p.2 = 0 ∨ p.2 = 1) :
    ∃ d : AnnularCollaredClosedCover.Data
      (AnnularPrismHalfCollars.collar e hC hcover hends)
      a0 (band e (1 / 4) (3 / 4))ᶜ (closedBand e (1 / 4) (3 / 4)),
      d.cover.U = (level e (1 / 2))ᶜ ∧ d.cover.V = band e 0 1 ∧
        ∀ i, d.cover.component i =
          band e (AnnularPrismHalfCollars.lower i) (AnnularPrismHalfCollars.upper i) := by
  let P := (band e (1 / 4) (3 / 4))ᶜ
  let Q := closedBand e (1 / 4) (3 / 4)
  let c := AnnularPrismHalfCollars.collar e hC hcover hends
  have hPQ : P ∪ Q = univ := closed_cut_cover e (1 / 4) (3 / 4)
  have hmeet : P ∩ Q = range (AnnularPrismHalfCollars.seam e) :=
    (closed_cut_meet e (by norm_num : (1 : ℝ) / 4 ≤ 3 / 4)).trans
      (AnnularPrismHalfCollars.seam_range e).symm
  obtain ⟨hPcl, hQcl⟩ := closed_cut_regular e hC hcover hends
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (3 : ℝ) / 4 < 1)
    (by norm_num : (1 : ℝ) / 4 < 3 / 4)
  letI : PathConnectedSpace P := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_remainder e hCpath hcover hends
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (3 : ℝ) / 4 ≤ 1)
      (by norm_num : (1 : ℝ) / 4 ≤ 3 / 4))
  letI : PathConnectedSpace Q := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_closedBand e (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (3 : ℝ) / 4 ≤ 1) (by norm_num : (1 : ℝ) / 4 ≤ 3 / 4))
  obtain ⟨d⟩ := AnnularCollaredClosedCover.exists_actual_cover c a0 hPQ hmeet hPcl hQcl
  refine ⟨d, ?_, ?_, ?_⟩
  · rw [d.left_set, domainNeighborhood, d.collar_range,
      interior_eq_compl_of_closure_sdiff_eq hPQ hQcl]
    change Qᶜ ∪ (AnnularPrismHalfCollars.collar e hC hcover hends).range = _
    rw [AnnularPrismHalfCollars.collar_range]
    exact complement_midpoint_identity e
  · rw [d.right_set, domainNeighborhood, reverse_range, d.collar_range,
      interior_eq_compl_of_closure_sdiff_eq ((union_comm Q P).trans hPQ) hPcl]
    change ((band e (1 / 4) (3 / 4))ᶜ)ᶜ ∪
      (AnnularPrismHalfCollars.collar e hC hcover hends).range = _
    rw [compl_compl, AnnularPrismHalfCollars.collar_range]
    exact interior_product_identity e
  · intro i
    rw [d.component_set,
      AnnularCollaredClosedCover.component_eq_of_same_range c d.collar d.collar_range i]
    exact AnnularPrismHalfCollars.collar_branch_range e hC hcover hends i

end RauzyN4.AnnularActualPrismCover
