import RauzyN4.AnnularActualPrismCover

/-! Actual covers of a nonseparating product cut.  The closed cut's
connectedness may be obtained from the original core complement via
an explicitly constructed neighborhood homotopy equivalence.  No
connectedness of an independently chosen outer remainder is assumed. -/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology
open RauzyN4.TerminalCollarPrimitives

namespace RauzyN4.NonseparatingPrismCover

open AnnularPrismClosedCut AnnularActualPrismCover

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
  {W : Set X} (e : (A × unitInterval) ≃ₜ W)

/-- The original core complement deforms onto the literal quarter cut.
This pays connectedness of that same cut directly. -/
theorem cut_pathConnected_of_core_complement
    [CompactSpace A] [T2Space X]
    {C : Set X} (hC : IsClosed C) (hcover : C ∪ W = univ)
    (hends : ∀ p : A × unitInterval, (e p : X) ∈ C ↔ p.2 = 0 ∨ p.2 = 1)
    (hcore : IsPathConnected (level e (1 / 2))ᶜ) :
    IsPathConnected (band e (1 / 4) (3 / 4))ᶜ := by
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
  have hPclosed : IsClosed P := by
    change IsClosed (band e (1 / 4) (3 / 4))ᶜ
    rw [← hPcl]
    exact isClosed_closure
  have hfront : frontier P = range (AnnularPrismHalfCollars.seam e) :=
    (frontier_eq_inter_of_closure_sdiff_eq hPQ hPcl hQcl).trans hmeet
  have hside : ∀ p : (Bool × A) × ℝ, c.toFun p ∈ P ↔ p.2 ≤ 0 :=
    AnnularPrismHalfCollars.collar_mem_outer_iff e hC hcover hends
  let he := TerminalCollarNeighborhoodEquivalence.domainHomotopyEquiv
    c hPclosed hfront.subset hside
  have hU : domainNeighborhood c P = (level e (1 / 2))ᶜ := by
    rw [domainNeighborhood, interior_eq_compl_of_closure_sdiff_eq hPQ hQcl]
    change Qᶜ ∪ (AnnularPrismHalfCollars.collar e hC hcover hends).range = _
    rw [AnnularPrismHalfCollars.collar_range]
    exact complement_midpoint_identity e
  letI : PathConnectedSpace (domainNeighborhood c P) :=
    isPathConnected_iff_pathConnectedSpace.mp (hU.symm ▸ hcore)
  letI : PathConnectedSpace P := pathConnectedSpace_of_homotopyEquiv he
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance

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
theorem exists_actual_cover_of_cut_connected [CompactSpace A] [PathConnectedSpace A]
    [T2Space X] (a0 : A) {C : Set X} (hC : IsClosed C) (hCut : IsPathConnected (band e (1 / 4) (3 / 4))ᶜ)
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
  letI : PathConnectedSpace P := isPathConnected_iff_pathConnectedSpace.mp hCut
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


/-- Nonseparation of the original middle core is sufficient for the
complete actual cover, with its exact bands and pointwise inverse
identifications. -/
theorem exists_actual_cover_of_core_complement
    [CompactSpace A] [PathConnectedSpace A] [T2Space X] (a0 : A)
    {C : Set X} (hC : IsClosed C) (hcover : C ∪ W = univ)
    (hends : ∀ p : A × unitInterval, (e p : X) ∈ C ↔ p.2 = 0 ∨ p.2 = 1)
    (hcore : IsPathConnected (level e (1 / 2))ᶜ) :
    ∃ d : AnnularCollaredClosedCover.Data
      (AnnularPrismHalfCollars.collar e hC hcover hends)
      a0 (band e (1 / 4) (3 / 4))ᶜ (closedBand e (1 / 4) (3 / 4)),
      d.cover.U = (level e (1 / 2))ᶜ ∧ d.cover.V = band e 0 1 ∧
        ∀ i, d.cover.component i =
          band e (AnnularPrismHalfCollars.lower i) (AnnularPrismHalfCollars.upper i) :=
  exists_actual_cover_of_cut_connected e a0 hC
    (cut_pathConnected_of_core_complement e hC hcover hends hcore) hcover hends

end RauzyN4.NonseparatingPrismCover
