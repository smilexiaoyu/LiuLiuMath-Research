import RauzyN4.OriginalRootSeedProperStrataData
import RauzyN4.OriginalRootSeedExclusiveData00
import RauzyN4.OriginalRootSeedExclusiveData01
import RauzyN4.OriginalRootSeedExclusiveData02
import RauzyN4.OriginalRootSeedExclusiveData03
import RauzyN4.OriginalRootSeedExclusiveData04
import RauzyN4.OriginalRootSeedExclusiveData05

noncomputable section
open Set
namespace RauzyN4.Coloured.Common.Cofaces.ExactStrata.Seed
open Faces Faces.Finite
set_option autoImplicit false
set_option maxHeartbeats 20000000

theorem singleton_exact_00 (c : Cell) (hc : c ∈ (rootCover 0).members) :
    (exactStratum (rootCover 0).members [c]).Nonempty := by
  have hm : c = (27,![-1,0,0,1]) ∨ c = (34,![-1,0,0,1]) ∨ c = (37,![-1,0,0,1]) := by
    simpa [rootCover,root_cover_00] using hc
  rcases hm with rfl | rfl | rfl
  · exact r00c0_exact
  · exact r00c1_exact
  · exact r00c2_exact

theorem singleton_exact_01 (c : Cell) (hc : c ∈ (rootCover 1).members) :
    (exactStratum (rootCover 1).members [c]).Nonempty := by
  have hm : c = (25,![-1,0,1,0]) ∨ c = (32,![-1,0,1,0]) := by
    simpa [rootCover,root_cover_01] using hc
  rcases hm with rfl | rfl
  · exact r01c0_exact
  · exact r01c1_exact

theorem singleton_exact_02 (c : Cell) (hc : c ∈ (rootCover 2).members) :
    (exactStratum (rootCover 2).members [c]).Nonempty := by
  have hm : c = (22,![-1,1,0,0]) := by
    simpa [rootCover,root_cover_02] using hc
  rcases hm with rfl
  exact r02c0_exact

theorem singleton_exact_03 (c : Cell) (hc : c ∈ (rootCover 3).members) :
    (exactStratum (rootCover 3).members [c]).Nonempty := by
  have hm : c = (13,![0,-1,0,1]) ∨ c = (14,![0,-1,0,1]) ∨ c = (31,![0,-1,0,1]) ∨ c = (36,![0,-1,0,1]) := by
    simpa [rootCover,root_cover_03] using hc
  rcases hm with rfl | rfl | rfl | rfl
  · exact r03c0_exact
  · exact r03c1_exact
  · exact r03c2_exact
  · exact r03c3_exact

theorem singleton_exact_04 (c : Cell) (hc : c ∈ (rootCover 4).members) :
    (exactStratum (rootCover 4).members [c]).Nonempty := by
  have hm : c = (10,![0,-1,1,0]) ∨ c = (11,![0,-1,1,0]) ∨ c = (30,![0,-1,1,0]) := by
    simpa [rootCover,root_cover_04] using hc
  rcases hm with rfl | rfl | rfl
  · exact r04c0_exact
  · exact r04c1_exact
  · exact r04c2_exact

theorem singleton_exact_05 (c : Cell) (hc : c ∈ (rootCover 5).members) :
    (exactStratum (rootCover 5).members [c]).Nonempty := by
  have hm : c = (6,![0,0,-1,1]) ∨ c = (7,![0,0,-1,1]) ∨ c = (19,![0,0,-1,1]) ∨ c = (20,![0,0,-1,1]) ∨ c = (35,![0,0,-1,1]) := by
    simpa [rootCover,root_cover_05] using hc
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact r05c0_exact
  · exact r05c1_exact
  · exact r05c2_exact
  · exact r05c3_exact
  · exact r05c4_exact

theorem singleton_exact_06 (c : Cell) (hc : c ∈ (rootCover 6).members) :
    (exactStratum (rootCover 6).members [c]).Nonempty := by
  have hm : c = (6,![0,0,0,0]) ∨ c = (7,![0,0,0,0]) ∨ c = (19,![0,0,0,0]) ∨ c = (20,![0,0,0,0]) ∨ c = (35,![0,0,0,0]) := by
    simpa [rootCover,root_cover_06] using hc
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact r06c0_exact
  · exact r06c1_exact
  · exact r06c2_exact
  · exact r06c3_exact
  · exact r06c4_exact

theorem singleton_exact_07 (c : Cell) (hc : c ∈ (rootCover 7).members) :
    (exactStratum (rootCover 7).members [c]).Nonempty := by
  have hm : c = (10,![0,0,0,0]) ∨ c = (11,![0,0,0,0]) ∨ c = (30,![0,0,0,0]) := by
    simpa [rootCover,root_cover_07] using hc
  rcases hm with rfl | rfl | rfl
  · exact r07c0_exact
  · exact r07c1_exact
  · exact r07c2_exact

theorem singleton_exact_08 (c : Cell) (hc : c ∈ (rootCover 8).members) :
    (exactStratum (rootCover 8).members [c]).Nonempty := by
  have hm : c = (13,![0,0,0,0]) ∨ c = (14,![0,0,0,0]) ∨ c = (31,![0,0,0,0]) ∨ c = (36,![0,0,0,0]) := by
    simpa [rootCover,root_cover_08] using hc
  rcases hm with rfl | rfl | rfl | rfl
  · exact r08c0_exact
  · exact r08c1_exact
  · exact r08c2_exact
  · exact r08c3_exact

theorem singleton_exact_09 (c : Cell) (hc : c ∈ (rootCover 9).members) :
    (exactStratum (rootCover 9).members [c]).Nonempty := by
  have hm : c = (22,![0,0,0,0]) := by
    simpa [rootCover,root_cover_09] using hc
  rcases hm with rfl
  exact r09c0_exact

theorem singleton_exact_10 (c : Cell) (hc : c ∈ (rootCover 10).members) :
    (exactStratum (rootCover 10).members [c]).Nonempty := by
  have hm : c = (25,![0,0,0,0]) ∨ c = (32,![0,0,0,0]) := by
    simpa [rootCover,root_cover_10] using hc
  rcases hm with rfl | rfl
  · exact r10c0_exact
  · exact r10c1_exact

theorem singleton_exact_11 (c : Cell) (hc : c ∈ (rootCover 11).members) :
    (exactStratum (rootCover 11).members [c]).Nonempty := by
  have hm : c = (27,![0,0,0,0]) ∨ c = (34,![0,0,0,0]) ∨ c = (37,![0,0,0,0]) := by
    simpa [rootCover,root_cover_11] using hc
  rcases hm with rfl | rfl | rfl
  · exact r11c0_exact
  · exact r11c1_exact
  · exact r11c2_exact

theorem all_seed_singletons_exact (r : Fin 12) (c : Cell) (hc : c ∈ (rootCover r).members) :
    (exactStratum (rootCover r).members [c]).Nonempty := by
  fin_cases r
  · exact singleton_exact_00 c hc
  · exact singleton_exact_01 c hc
  · exact singleton_exact_02 c hc
  · exact singleton_exact_03 c hc
  · exact singleton_exact_04 c hc
  · exact singleton_exact_05 c hc
  · exact singleton_exact_06 c hc
  · exact singleton_exact_07 c hc
  · exact singleton_exact_08 c hc
  · exact singleton_exact_09 c hc
  · exact singleton_exact_10 c hc
  · exact singleton_exact_11 c hc

def exactMasks : Fin 12 → List ℕ := ![[1,2,4,5,6,7],[1,2,3],[1],[1,2,3,4,6,8,10,12,14],[1,2,3,4,6],[1,2,3,4,8,10,12,15,16,18,19,24,26],[1,2,3,4,8,10,12,15,16,18,19,24,26],[1,2,3,4,6],[1,2,3,4,6,8,10,12,14],[1],[1,2,3],[1,2,4,5,6,7]]

theorem exact_mask_counts : (List.finRange 12).foldl
    (fun n r => n + (exactMasks r).length) 0 = 74 := by decide +kernel

end RauzyN4.Coloured.Common.Cofaces.ExactStrata.Seed
