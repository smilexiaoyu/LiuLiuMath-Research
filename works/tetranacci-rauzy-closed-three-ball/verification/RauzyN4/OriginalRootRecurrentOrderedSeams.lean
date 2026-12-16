import RauzyN4.OriginalRecurrentSeamOrderTable

/-! Every actual high-hit point reaches one of 58 certified ordered-seam
marked carriers in at most seven steps. All original point/translation
data are retained. No local H2 value or manifold chart is concluded. -/
noncomputable section
open Set CategoryTheory
open DifferentialGeometry.Topology
namespace RauzyN4.PunctureGeometry.CompleteHitTower.SeamOrder
open Coloured.Common Coloured.Common.Cofaces Coloured.Common.Cofaces.Faces
open Coloured.Common.Cofaces.ExactStrata Coloured.Common.OriginalLC1
open HighHitDynamics CarrierCuts
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
attribute [local irreducible] nextIndex successorMask fourthIndex

theorem phase_ids_subset : phaseIds ⊆ survivingRecurrentRows := by
  intro i hi
  obtain ⟨D,hD,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
  have hc := phases_checked D hD
  subst i
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_sdiff.mpr ⟨?_,hc.2.1⟩,hc.2.2.1⟩
  apply (mem_high_rows D.row.id).mpr
  rw [D.row.binding]
  exact hc.1

theorem phase_ids_complete : phaseIds = survivingRecurrentRows := by
  exact Finset.eq_of_subset_of_card_le phase_ids_subset
    (by rw [phase_ids_card,surviving_recurrent_count])

/-- A finite successor choice is justified on the full necessary 220-row
family; the chosen target has a complete checked ordered-seam plan. -/
theorem recurrent_reaches_plan (i : Fin 1220) (hi : i ∈ survivingRecurrentRows) :
    ∃ k : Fin 4, ∃ D ∈ plans, (nextIndex^[k.val]) i = D.row.id := by
  rw [← phase_ids_complete] at hi
  obtain ⟨P,hP,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
  have hc := phases_checked P hP
  obtain ⟨D,hD,ht⟩ := List.mem_map.mp (List.mem_toFinset.mp hc.2.2.2.1)
  refine ⟨P.steps,D,hD,?_⟩
  rw [← he,hc.2.2.2.2,ht]

/-- The target is reached on an actual point-retaining original orbit. -/
theorem original_high_hit_ordered_position (r : Fin 12) (x : rootContact r)
    (n : ℕ) (h : 3 ≤ (rootHitSet r n x).card) :
    ∃ k : Fin 4, ∃ D ∈ plans, ∃ P : Position r (n+4+k.val) x,
      P.index = D.row.id := by
  have hm : 3 ≤ multiplicity r n x := by rwa [multiplicity_eq_full_hit_card]
  let P : HighPosition r n x := ⟨trace r x n,hm⟩
  let Q := markedOrbit P 4
  obtain ⟨k,D,hD,he⟩ := recurrent_reaches_plan Q.position.index
    (recurrent_high_position_survives P)
  refine ⟨k,D,hD,(markedOrbit Q k.val).position,?_⟩
  rw [markedOrbit_index]
  exact he

variable (D : Plan) (hd : D.Checks)

def Plan.point : carrier D.row.value.members :=
  ⟨D.marker,by
    obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil _ D.row.value.nonempty
    exact mem_iUnion₂.mpr ⟨c,hc,(D.marker_in_joint hd).2 c hc⟩⟩

variable {r : Fin 12} {n : ℕ} {x : rootContact r}
  (P : Position r n x) (he : P.index = D.row.id)

def Plan.carrierChart : carrier D.row.value.members ≃ₜ rootGermEnvelope r n x :=
  (Homeomorph.setCongr (by
    change carrier D.row.value.members = carrier (Table.row P.index).members
    rw [he,D.row.binding])).trans P.rowEnvelopeHomeomorph

include hd he in
theorem Plan.normalized_marker : P.normalizedPoint.val = D.marker := by
  have hrow : Table.row P.index = D.row.value := he ▸ D.row.binding
  have hx : P.normalizedPoint.val ∈ contact D.row.value.common :=
    Eq.mp (congrArg (fun R : Row => P.normalizedPoint.val ∈ contact R.common) hrow)
      P.normalizedPoint_in_common
  rw [contact_singleton hd.2.2.2.1] at hx
  exact mem_singleton_iff.mp hx

theorem Plan.carrierChart_marker :
    D.carrierChart P he (D.point hd) =
      ⟨x,rootGermOpen_subset r n x (rootGermOpen_self r n x)⟩ := by
  have hh : (Homeomorph.setCongr (by
      change carrier D.row.value.members = carrier (Table.row P.index).members
      rw [he,D.row.binding])) (D.point hd) = P.normalizedPoint := by
    apply Subtype.ext
    exact (D.normalized_marker hd P he).symm
  exact (congrArg P.rowEnvelopeHomeomorph hh).trans P.normalizedPoint_maps

end RauzyN4.PunctureGeometry.CompleteHitTower.SeamOrder
