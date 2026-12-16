import RauzyN4.ColouredArcRanges
import RauzyN4.VariableZipperHomeomorph

/-! Sixty-eight complete original coloured triple arcs, including their
exact endpoints and all finite child exits. No preassigned arc label is
used as a topological hypothesis. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.Coloured.Common.ArcGeometry
open Data FiniteData
set_option maxHeartbeats 4000000

/-- Consecutive children meet in precisely their common end, not just in a
point found by a numerical witness. -/
theorem adjacent_intersection (s : ArcId) (i j : Fin 3)
    (hj : j.val ≤ (ArcData.lastIndex s).val) (hij : i.val+1=j.val) :
    branchSet s i ∩ branchSet s j=
      {branchAffine (ArcData.label s i) (point (ArcData.target s i) (ArcData.slotEnd s i 1))} := by
  obtain ⟨hn,hs,he⟩ := ArcData.adjacent_checked s i j hj hij
  rw [branchSet_as_row,branchSet_as_row,
    branch_intersection_normalized _ _ _ _ hn,contact_singleton hs,image_singleton]
  have hp := congrArg Kernel.rationalPoint he
  simp only [rationalPoint_combo] at hp
  exact congrArg (fun x : R4 => ({x} : Set R4)) hp.symm

theorem nonadjacent_intersection (s : ArcId) (i j : Fin 3)
    (hj : j.val ≤ (ArcData.lastIndex s).val) (hij : i.val+1<j.val) :
    branchSet s i ∩ branchSet s j=∅ := by
  have hi : i.val ≤ (ArcData.lastIndex s).val := by omega
  rw [branchSet_as_row,branchSet_as_row]
  rcases ArcData.nonadjacent_checked s i j hj hij with hn|⟨hr,hn⟩
  · exact branch_intersection_empty_of_not_viable
      (ArcData.edges_checked s i hi) (ArcData.edges_checked s j hj) hn
  · rw [branch_intersection_normalized _ _ _ _ hn,contact_empty_of_rank _ hr,image_empty]

theorem neighboring_seam (s : ArcId) (i j : Fin 3) (hij : i.val+1=j.val) :
    branchAffine (ArcData.label s i) (point (ArcData.target s i) (ArcData.slotEnd s i 1))=
    branchAffine (ArcData.label s j) (point (ArcData.target s j) (ArcData.slotEnd s j 0)) := by
  fin_cases i <;> fin_cases j <;> norm_num at hij
  · exact zipperData.seam s 0
  · exact zipperData.seam s 1

def chainData : VariableZipper.ChainData zipperData where
  toCarrierData := carrierData
  distinct s := fun h => ArcData.end_ne_checked s (certified_rationalPoint_injective h)
  cross s i j hi hj hij x hx hy := by
    have hm : x ∈ branchSet s i ∩ branchSet s j := ⟨hx,hy⟩
    by_cases ha : i.val+1=j.val
    · rw [adjacent_intersection s i j hj ha] at hm
      have he : x=branchAffine (ArcData.label s i) (point (ArcData.target s i) (ArcData.slotEnd s i 1)) := hm
      refine ⟨ha,?_,?_⟩
      · exact he
      · exact he.trans (neighboring_seam s i j ha)
    · rw [nonadjacent_intersection s i j hj (by omega)] at hm
      exact (notMem_empty x hm).elim
  weight s := (ArcData.weight s:ℝ)
  weight_pos s := by exact_mod_cast lt_of_lt_of_le (by decide : 0<6) (ArcData.weight_bounds_checked s).1
  weight_le s := by exact_mod_cast (ArcData.weight_bounds_checked s).2
  parameter_contraction s j hj := by
    have hh : (10:ℝ)*ArcData.weight s ≤ 9*((ArcData.lastIndex s).val+1)*ArcData.weight (ArcData.target s j) := by
      exact_mod_cast ArcData.parameter_contraction_checked s j hj
    change (ArcData.weight s:ℝ) ≤ (9/10 : ℝ)*VariableZipper.denom zipperData s*(ArcData.weight (ArcData.target s j):ℝ)
    unfold VariableZipper.denom
    change (ArcData.weight s:ℝ) ≤ (9/10 : ℝ)*((ArcData.lastIndex s).val+1)*(ArcData.weight (ArcData.target s j):ℝ)
    nlinarith

/-- The actual homeomorphism onto each original triple contact. -/
def originalArcHomeomorph (s : ArcId) : ReversingZipper.Interval ≃ₜ originalArc s :=
  chainData.homeomorph zipperData s

theorem originalArcHomeomorph_endpoints (s : ArcId) (k : Fin 2) :
    (originalArcHomeomorph s (VariableZipper.endParam k):R4)=point s k :=
  chainData.homeomorph_endpoint zipperData s k

theorem all_sixty_eight_original_arcs : ∀ s : ArcId,
    Nonempty (Set.Icc (0:ℝ) 1 ≃ₜ contact (ArcData.arcId s)) := fun s => ⟨originalArcHomeomorph s⟩

end RauzyN4.Coloured.Common.ArcGeometry
