import RauzyN4.OriginalRootCompleteGermPruning

/-! Necessary all-scale pointed-germ reductions after the original local-H1
cut test. The remaining labels are NOT asserted to be topological types or
even all attainable. No local H2 or plane/half-plane conclusion is made. -/
noncomputable section
open Set CategoryTheory
open DifferentialGeometry.Topology
namespace RauzyN4.PunctureGeometry.CompleteHitTower.CarrierCuts
open Coloured.Common Coloured.Common.Cofaces Coloured.Common.Cofaces.Faces
open Coloured.Common.Cofaces.ExactStrata Coloured.Common.OriginalLC1
open HighHitDynamics
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000

def survivingHighRows : Finset (Fin 1220) := highIndices.toFinset \ cutIndices

def survivingRecurrentRows : Finset (Fin 1220) :=
  survivingHighRows.filter (fun i => fourthIndex i = i)

theorem mem_high_rows (i : Fin 1220) :
    i ∈ highIndices.toFinset ↔ 3 ≤ (Table.row i).members.toFinset.card := by
  simp [highIndices]

theorem mem_recurrent_rows (i : Fin 1220) :
    i ∈ recurrentIndices.toFinset ↔
      3 ≤ (Table.row i).members.toFinset.card ∧ fourthIndex i = i := by
  simp [recurrentIndices,highIndices,nextIndex_iterate_four,and_comm]

theorem high_rows_card : highIndices.toFinset.card = 964 := by
  have hd : highIndices.Nodup := by
    unfold highIndices
    exact (List.nodup_finRange 1220).filter _
  rw [List.toFinset_card_of_nodup hd]
  exact high_row_count

theorem recurrent_rows_card : recurrentIndices.toFinset.card = 456 := by
  have hd : recurrentIndices.Nodup := by
    unfold recurrentIndices highIndices
    exact ((List.nodup_finRange 1220).filter _).filter _
  rw [List.toFinset_card_of_nodup hd]
  exact recurrent_row_count

theorem cut_pair_count :
    (cutIndices.filter (fun i => (Table.row i).members.toFinset.card = 2)).card = 150 := by
  rw [filtered_cut_indices (fun _ R => R.members.toFinset.card = 2)]
  decide +kernel

theorem cut_high_count : (highIndices.toFinset ∩ cutIndices).card = 463 := by
  have he : highIndices.toFinset ∩ cutIndices =
      cutIndices.filter (fun i => 3 ≤ (Table.row i).members.toFinset.card) := by
    ext i
    simp only [Finset.mem_inter,Finset.mem_filter,mem_high_rows]
    exact and_comm
  rw [he,filtered_cut_indices (fun _ R => 3 ≤ R.members.toFinset.card)]
  decide +kernel

theorem surviving_high_count : survivingHighRows.card = 501 := by
  rw [survivingHighRows,Finset.card_sdiff,Finset.inter_comm,high_rows_card,cut_high_count]

theorem surviving_recurrent_eq : survivingRecurrentRows =
    recurrentIndices.toFinset \ cutIndices := by
  ext i
  simp only [survivingRecurrentRows,survivingHighRows,Finset.mem_filter,
    Finset.mem_sdiff,mem_high_rows,mem_recurrent_rows]
  tauto

theorem cut_recurrent_count : (cutIndices ∩ recurrentIndices.toFinset).card = 236 := by
  have he : cutIndices ∩ recurrentIndices.toFinset =
      cutIndices.filter (fun i =>
        3 ≤ (Table.row i).members.toFinset.card ∧ fourthIndex i = i) := by
    ext i
    simp only [Finset.mem_inter,Finset.mem_filter,mem_recurrent_rows]
  rw [he,filtered_cut_indices (fun i R => 3 ≤ R.members.toFinset.card ∧ fourthIndex i = i)]
  decide +kernel

theorem surviving_recurrent_count : survivingRecurrentRows.card = 220 := by
  rw [surviving_recurrent_eq,Finset.card_sdiff,recurrent_rows_card,cut_recurrent_count]

attribute [local irreducible] nextIndex successorMask fourthIndex

theorem actual_high_position_survives {r : Fin 12} {n : ℕ} {x : rootContact r}
    (P : Position r n x) (h : 3 ≤ multiplicity r n x) : P.index ∈ survivingHighRows := by
  apply Finset.mem_sdiff.mpr
  refine ⟨?_,actual_position_not_cut P⟩
  apply (mem_high_rows P.index).mpr
  rw [P.row_card_eq_multiplicity]
  exact h

theorem recurrent_high_position_survives {r : Fin 12} {n : ℕ} {x : rootContact r}
    (P : HighPosition r n x) : (markedOrbit P 4).position.index ∈ survivingRecurrentRows := by
  refine Finset.mem_filter.mpr ⟨actual_high_position_survives _ (markedOrbit P 4).high,?_⟩
  rw [← nextIndex_iterate_four]
  have hp := markedOrbit_row_period P 0
  simp only [Nat.zero_add,markedOrbit_index] at hp
  rw [markedOrbit_index,← Function.iterate_add_apply]
  exact hp

/-- At most 220 marked occurrence rows remain for any original high-hit germ;
not 220 pairwise nonhomeomorphic germs, and not a standard-space recognition. -/
theorem original_high_hit_surviving_recurrent_model (r : Fin 12) (x : rootContact r)
    (n : ℕ) (h : 3 ≤ (rootHitSet r n x).card) :
    ∃ i : HighHitIndex, i.val ∈ survivingRecurrentRows ∧
      ∀ d : ℕ, Nonempty (OriginalIntegralHomology.rootLocalHomology r x d ≅
        integralLocalHomology d (highHitPoint i)) := by
  have hm : 3 ≤ multiplicity r n x := by rwa [multiplicity_eq_full_hit_card]
  let P : HighPosition r n x := ⟨trace r x n,hm⟩
  let Q := markedOrbit P 4
  exact ⟨Q.position.highHitIndex Q.high,recurrent_high_position_survives P,
    fun d => ⟨Q.position.highHitLocalHomologyIso Q.high d⟩⟩

end RauzyN4.PunctureGeometry.CompleteHitTower.CarrierCuts
