import RauzyN4.OriginalHighHitStorageBindings
import RauzyN4.OriginalHighHitPeriodCertificates
import RauzyN4.OriginalHighHitSuccessorCertificate00
import RauzyN4.OriginalHighHitSuccessorCertificate01
import RauzyN4.OriginalHighHitSuccessorCertificate02
import RauzyN4.OriginalHighHitSuccessorCertificate03
import RauzyN4.OriginalHighHitSuccessorCertificate04
import RauzyN4.OriginalHighHitSuccessorCertificate05
import RauzyN4.OriginalHighHitSuccessorCertificate06
import RauzyN4.OriginalHighHitSuccessorCertificate07
import RauzyN4.OriginalHighHitSuccessorCertificate08
import RauzyN4.OriginalHighHitSuccessorCertificate09
import RauzyN4.OriginalHighHitSuccessorCertificate10
import RauzyN4.OriginalHighHitSuccessorCertificate11
import RauzyN4.OriginalHighHitSuccessorCertificate12
import RauzyN4.OriginalHighHitSuccessorCertificate13
import RauzyN4.OriginalHighHitSuccessorCertificate14
import RauzyN4.OriginalHighHitSuccessorCertificate15
import RauzyN4.OriginalHighHitSuccessorCertificate16
import RauzyN4.OriginalHighHitSuccessorCertificate17
import RauzyN4.OriginalHighHitSuccessorCertificate18
import RauzyN4.OriginalHighHitSuccessorCertificate19

noncomputable section
open Set
namespace RauzyN4.PunctureGeometry.CompleteHitTower.HighHitDynamics
open Coloured.Common Coloured.Common.Cofaces Coloured.Common.Cofaces.Faces
open Coloured.Common.Cofaces.Faces.Finite
open Coloured.Common.Cofaces.ExactStrata.Renormalization
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

def expectedCandidateCount : Fin 20 → ℕ := ![21, 31, 65, 60, 47, 43, 54, 74, 50, 55, 59, 53, 54, 56, 55, 59, 59, 59, 61, 61]
def expectedRejectedCount : Fin 20 → ℕ := ![6, 0, 28, 20, 0, 0, 0, 36, 2, 8, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem all_block_certificates (b : Fin 20) : blockCheck b = true ∧
    blockCandidateCount b = expectedCandidateCount b ∧
    blockRejectedCount b = expectedRejectedCount b := by
  fin_cases b
  · exact block_certificate_00
  · exact block_certificate_01
  · exact block_certificate_02
  · exact block_certificate_03
  · exact block_certificate_04
  · exact block_certificate_05
  · exact block_certificate_06
  · exact block_certificate_07
  · exact block_certificate_08
  · exact block_certificate_09
  · exact block_certificate_10
  · exact block_certificate_11
  · exact block_certificate_12
  · exact block_certificate_13
  · exact block_certificate_14
  · exact block_certificate_15
  · exact block_certificate_16
  · exact block_certificate_17
  · exact block_certificate_18
  · exact block_certificate_19

def rowBlockEquiv : (Fin 20 × Fin 61) ≃ Fin 1220 where
  toFun p := blockIndex p.1 p.2
  invFun i := (⟨i.val/61,by omega⟩,⟨i.val%61,by omega⟩)
  left_inv p := by
    apply Prod.ext <;> apply Fin.ext <;> dsimp [blockIndex] <;> omega
  right_inv i := by
    apply Fin.ext
    dsimp [blockIndex]
    omega

theorem row_decode (i : Fin 1220) :
    blockIndex ⟨i.val/61,by omega⟩ ⟨i.val%61,by omega⟩ = i :=
  rowBlockEquiv.apply_symm_apply i

theorem checked_at_row (i : Fin 1220) (hi : 3 ≤ (Table.row i).members.toFinset.card) :
    stepCheckBool i = true ∧ maskFaithfulBool i = true := by
  let b : Fin 20 := ⟨i.val/61,by omega⟩
  let k : Fin 61 := ⟨i.val%61,by omega⟩
  have h := List.all_eq_true.mp (all_block_certificates b).1 k (List.mem_finRange k)
  have he : blockIndex b k = i := row_decode i
  change (if 3 ≤ (Table.row (blockIndex b k)).members.toFinset.card then
    stepCheckBool (blockIndex b k) && maskFaithfulBool (blockIndex b k) else true) = true at h
  rw [he,if_pos hi] at h
  exact (Bool.and_eq_true _ _).mp h

theorem table_successors_checked : ∀ i : Fin 1220,
    3 ≤ (Table.row i).members.toFinset.card → StepCheck i :=
  fun i hi => stepCheckBool_sound i (checked_at_row i hi).1

theorem table_full_origin_masks_faithful : ∀ i : Fin 1220,
    3 ≤ (Table.row i).members.toFinset.card → ∀ g ∈ parentCompleteGoods i,
      sameCells (select (Table.row i).expanded g.1)
        (select (Table.row i).expanded (successorMask i)) →
      g.1 = successorMask i := by
  intro i hi g hg he
  have h := List.all_eq_true.mp (checked_at_row i hi).2 g hg
  simpa only [he,ite_true,beq_iff_eq] using h

theorem parent_complete_candidate_count : (List.finRange 20).foldl
    (fun n b => n + blockCandidateCount b) 0 = 1076 := by
  have h : blockCandidateCount = expectedCandidateCount := funext (fun b => (all_block_certificates b).2.1)
  rw [h]
  decide +kernel

theorem rejected_candidate_count : (List.finRange 20).foldl
    (fun n b => n + blockRejectedCount b) 0 = 112 := by
  have h : blockRejectedCount = expectedRejectedCount := funext (fun b => (all_block_certificates b).2.2)
  rw [h]
  decide +kernel

def selected (i : HighHitIndex) : Good :=
  Classical.choose (table_successors_checked i.val i.property)

theorem selected_spec (i : HighHitIndex) :
    selected i ∈ parentCompleteGoods i.val ∧
    (selected i).1 = successorMask i.val ∧ (selected i).2.1.id = nextIndex i.val ∧
    3 ≤ (Table.row (nextIndex i.val)).members.toFinset.card ∧
    ∀ h ∈ parentCompleteGoods i.val, (h.1 &&& (selected i).1) = h.1 :=
  Classical.choose_spec (table_successors_checked i.val i.property)

def nextHigh (i : HighHitIndex) : HighHitIndex :=
  ⟨nextIndex i.val,(selected_spec i).2.2.2.1⟩

theorem all_four_step_period_checked :
    ((List.finRange 1220).all (fun i => (nextIndex^[8]) i == (nextIndex^[4]) i)) = true := by
  apply List.all_eq_true.mpr
  intro i _
  simpa only [beq_iff_eq] using nextIndex_iterate_eight i

theorem table_four_step_period : ∀ i : Fin 1220,
    3 ≤ (Table.row i).members.toFinset.card →
      (nextIndex^[8]) i = (nextIndex^[4]) i := by
  intro i _
  have h := List.all_eq_true.mp all_four_step_period_checked i (List.mem_finRange i)
  simpa only [beq_iff_eq] using h

def highIndices : List (Fin 1220) :=
  (List.finRange 1220).filter (fun i => decide (3 ≤ (Table.row i).members.toFinset.card))

theorem high_row_count : highIndices.length = 964 := by decide +kernel

def recurrentIndices : List (Fin 1220) :=
  highIndices.filter (fun i => decide ((nextIndex^[4]) i = i))

theorem recurrent_row_count : recurrentIndices.length = 456 := by
  simp only [recurrentIndices,nextIndex_iterate_four]
  decide +kernel

theorem period_two_row_count :
    (recurrentIndices.filter (fun i => decide ((nextIndex^[2]) i = i))).length = 12 :=
  by
    simp only [recurrentIndices,nextIndex_iterate_four]
    change ((highIndices.filter (fun i => decide (fourthIndex i = i))).filter
      (fun i => decide (nextIndex (nextIndex i) = i))).length = 12
    simp only [nextIndex_twice]
    decide +kernel

theorem no_fixed_high_rows : ∀ i : Fin 1220,
    3 ≤ (Table.row i).members.toFinset.card → nextIndex i ≠ i := by
  decide +kernel

end RauzyN4.PunctureGeometry.CompleteHitTower.HighHitDynamics
