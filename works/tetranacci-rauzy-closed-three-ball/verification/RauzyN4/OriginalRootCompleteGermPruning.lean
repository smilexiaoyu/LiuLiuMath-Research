import RauzyN4.OriginalPointedCarrierCutsData00
import RauzyN4.OriginalPointedCarrierCutsData01
import RauzyN4.OriginalPointedCarrierCutsData02
import RauzyN4.OriginalPointedCarrierCutsData03
import RauzyN4.OriginalPointedCarrierCutsData04
import RauzyN4.OriginalPointedCarrierCutsData05
import RauzyN4.OriginalPointedCarrierCutsData06
import RauzyN4.OriginalPointedCarrierCutsData07
import RauzyN4.OriginalPointedCarrierCutsData08
import RauzyN4.OriginalPointedCarrierCutsData09

/-! Certificate-based pruning of positive rows that cannot occur as complete
original pointed germs. Surviving rows are NOT certified realizable or standard. -/
noncomputable section
open Set CategoryTheory
open DifferentialGeometry.Topology
namespace RauzyN4.PunctureGeometry.CompleteHitTower.CarrierCuts
open Coloured.Common Coloured.Common.Cofaces Coloured.Common.Cofaces.Faces
open Coloured.Common.Cofaces.ExactStrata Coloured.Common.OriginalLC1
open HighHitDynamics
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def plans : List Plan := plans00 ++ plans01 ++ plans02 ++ plans03 ++ plans04 ++ plans05 ++ plans06 ++ plans07 ++ plans08 ++ plans09

private theorem append_checked {A B : List Plan}
    (hA : ∀ D ∈ A, D.Checks) (hB : ∀ D ∈ B, D.Checks) :
    ∀ D ∈ A ++ B, D.Checks := by
  intro D h
  exact (List.mem_append.mp h).elim (hA D) (hB D)

theorem all_plans_checked : ∀ D ∈ plans, D.Checks :=
  append_checked (append_checked (append_checked (append_checked (append_checked (append_checked (append_checked (append_checked (append_checked (plans00_checked) plans01_checked) plans02_checked) plans03_checked) plans04_checked) plans05_checked) plans06_checked) plans07_checked) plans08_checked) plans09_checked

def cutIndices : Finset (Fin 1220) := (cutIds00 ++ cutIds01 ++ cutIds02 ++ cutIds03 ++ cutIds04 ++ cutIds05 ++ cutIds06 ++ cutIds07 ++ cutIds08 ++ cutIds09).toFinset

theorem cutIndices_eq_plan_ids : cutIndices = (plans.map (fun D => D.row.id)).toFinset := by
  simp only [plans,List.map_append,plans00_ids,plans01_ids,plans02_ids,plans03_ids,plans04_ids,plans05_ids,plans06_ids,plans07_ids,plans08_ids,plans09_ids,cutIndices]

theorem cut_indices_card : cutIndices.card = 613 := by decide +kernel

theorem actual_position_not_cut {r : Fin 12} {n : ℕ} {x : rootContact r}
    (P : Position r n x) : P.index ∉ cutIndices := by
  intro hi
  rw [cutIndices_eq_plan_ids] at hi
  obtain ⟨D,hD,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
  exact D.excludes_original_position (all_plans_checked D hD) P he.symm

/-- Transfer finite row predicates through the literal certified records.
Avoid repeatedly unfolding the large indexed table while counting cuts. -/
theorem filtered_cut_indices (p : Fin 1220 → Row → Prop)
    [∀ i R, Decidable (p i R)] :
    cutIndices.filter (fun i => p i (Table.row i)) =
      ((plans.filter (fun D => decide (p D.row.id D.row.value))).map
        (fun D => D.row.id)).toFinset := by
  ext i
  simp only [Finset.mem_filter,cutIndices_eq_plan_ids,List.mem_toFinset,
    List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨D,hD,he⟩,hp⟩
    refine ⟨D,⟨hD,?_⟩,he⟩
    simpa only [← he,D.row.binding] using hp
  · rintro ⟨D,⟨hD,hp⟩,he⟩
    refine ⟨⟨D,hD,he⟩,?_⟩
    simpa only [← he,D.row.binding] using hp

theorem original_trace_not_cut (r : Fin 12) (n : ℕ) (x : rootContact r) :
    (trace r x n).index ∉ cutIndices := actual_position_not_cut _

end RauzyN4.PunctureGeometry.CompleteHitTower.CarrierCuts
