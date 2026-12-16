import RauzyN4.OriginalCofaceExactStrata

/-! Exact proper-joint types of the complete 1220-row all-scale classifier.
The predicates inspect distinct original cells, not list multiplicities. -/
noncomputable section
namespace RauzyN4.Coloured.Common.Cofaces.ExactStrata
set_option autoImplicit false
set_option maxHeartbeats 200000000
set_option maxRecDepth 200000

theorem table_three_members_singleton : ∀ i : Fin 1220,
    3 ≤ (Table.row i).members.toFinset.card →
      (Table.row i).common ∈ Data.singletonIds := by decide +kernel

theorem table_proper_point_or_arc : ∀ i : Fin 1220,
    2 ≤ (Table.row i).members.toFinset.card →
      (Table.row i).common ∈ Data.singletonIds ∨
      ∃ a : ArcData.ArcId, (Table.row i).common = ArcData.arcId a := by decide +kernel

end RauzyN4.Coloured.Common.Cofaces.ExactStrata
