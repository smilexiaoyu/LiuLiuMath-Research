import RauzyN4.PeriodicStars

/-! Fourteen DISTINCT original periodic common-point witnesses. Maximality is
an arithmetic fact about full equal-scale tile families, not a disk theorem. -/
noncomputable section
open Set
namespace RauzyN4
set_option maxHeartbeats 4000000

theorem periodicStars_maximal : ∀ a c : Fin 4 → Bool,
    a ∈ nontrivialPeriods → periodicStar a ⊆ periodicStar c → a=c := by decide

theorem nontrivial_periodicPoint_injective : Set.InjOn periodicPoint (↑nontrivialPeriods) := by
  intro a ha c hc he
  have hza : ∃ i,a i=false := (Finset.mem_filter.mp ha).2.2
  have hzc : ∃ i,c i=false := (Finset.mem_filter.mp hc).2.2
  let U := periodicStar a ∪ periodicStar c
  have h0 : (0 : Z4) ∈ U := Finset.mem_union_left _ (periodicStar_zero a)
  have hA : ∀ q ∈ U,IsA3 q := by
    intro q hq
    rcases Finset.mem_union.mp hq with hq|hq
    · exact periodicStar_a3 a q hq
    · exact periodicStar_a3 c q hq
  have hN : (jointSet U).Nonempty := by
    refine ⟨periodicPoint a,?_⟩
    intro q hq
    rcases Finset.mem_union.mp hq with hq|hq
    · exact periodicStar_common_point a hza q hq
    · rw [he]
      exact periodicStar_common_point c hzc q hq
  have hs := compatible_subset_star h0 (joint_implies_compatible hN) hA
  have hsa : periodicStar a ⊆ periodicStar (topMask U) := Finset.subset_union_left.trans hs
  have hsc : periodicStar c ⊆ periodicStar (topMask U) := Finset.subset_union_right.trans hs
  exact (periodicStars_maximal a _ ha hsa).trans (periodicStars_maximal c _ hc hsc).symm

def fourteenPeriodicPoints : Finset R4 := nontrivialPeriods.image periodicPoint

theorem fourteenPeriodicPoints_card : fourteenPeriodicPoints.card=14 := by
  rw [fourteenPeriodicPoints,Finset.card_image_iff.mpr nontrivial_periodicPoint_injective,
    nontrivialPeriods_card]

theorem fourteenPeriodicPoints_mem_tile {x : R4} (hx : x ∈ fourteenPeriodicPoints) : x ∈ originalTile := by
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  exact periodicPoint_mem_tile a (Finset.mem_filter.mp ha).2.2

end RauzyN4
