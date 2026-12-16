import RauzyN4.OriginalCofaceProperStratumClassifier

noncomputable section
namespace RauzyN4.Coloured.Common.Cofaces.ExactStrata.Seed
open Faces Faces.Finite
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000

def plan_00 : ProperPlan (rootClassifier 0) where
  verdict := fun m => if m = 1 then .small else if m = 2 then .small else if m = 3 then .absorbed (37,![-1,0,0,1]) 7 else if m = 4 then .small else if m = 5 then .arc 38 else if m = 6 then .arc 57 else if m = 7 then .maximal else .small
  checked := by decide +kernel

def plan_01 : ProperPlan (rootClassifier 1) where
  verdict := fun m => if m = 1 then .small else if m = 2 then .small else if m = 3 then .arc 35 else .small
  checked := by decide +kernel

def plan_02 : ProperPlan (rootClassifier 2) where
  verdict := fun m => if m = 1 then .small else .small
  checked := by decide +kernel

def plan_03 : ProperPlan (rootClassifier 3) where
  verdict := fun m => if m = 1 then .small else if m = 2 then .small else if m = 3 then .arc 32 else if m = 4 then .small else if m = 6 then .arc 8 else if m = 8 then .small else if m = 10 then .arc 10 else if m = 12 then .arc 56 else if m = 14 then .maximal else .small
  checked := by decide +kernel

def plan_04 : ProperPlan (rootClassifier 4) where
  verdict := fun m => if m = 1 then .small else if m = 2 then .small else if m = 3 then .arc 26 else if m = 4 then .small else if m = 6 then .arc 7 else .small
  checked := by decide +kernel

def plan_05 : ProperPlan (rootClassifier 5) where
  verdict := fun m => if m = 1 then .small else if m = 2 then .small else if m = 3 then .arc 19 else if m = 4 then .small else if m = 5 then .absorbed (7,![0,0,-1,1]) 7 else if m = 6 then .absorbed (6,![0,0,-1,1]) 7 else if m = 7 then .absorbed (20,![0,0,-1,1]) 15 else if m = 8 then .small else if m = 9 then .absorbed (7,![0,0,-1,1]) 11 else if m = 10 then .arc 3 else if m = 11 then .absorbed (19,![0,0,-1,1]) 15 else if m = 12 then .arc 42 else if m = 13 then .absorbed (7,![0,0,-1,1]) 15 else if m = 14 then .absorbed (6,![0,0,-1,1]) 15 else if m = 15 then .maximal else if m = 16 then .small else if m = 17 then .absorbed (7,![0,0,-1,1]) 19 else if m = 18 then .arc 9 else if m = 19 then .maximal else if m = 24 then .arc 37 else if m = 26 then .maximal else .small
  checked := by decide +kernel

def plan_06 : ProperPlan (rootClassifier 6) where
  verdict := fun m => if m = 1 then .small else if m = 2 then .small else if m = 3 then .arc 19 else if m = 4 then .small else if m = 5 then .absorbed (7,![0,0,0,0]) 7 else if m = 6 then .absorbed (6,![0,0,0,0]) 7 else if m = 7 then .absorbed (20,![0,0,0,0]) 15 else if m = 8 then .small else if m = 9 then .absorbed (7,![0,0,0,0]) 11 else if m = 10 then .arc 3 else if m = 11 then .absorbed (19,![0,0,0,0]) 15 else if m = 12 then .arc 42 else if m = 13 then .absorbed (7,![0,0,0,0]) 15 else if m = 14 then .absorbed (6,![0,0,0,0]) 15 else if m = 15 then .maximal else if m = 16 then .small else if m = 17 then .absorbed (7,![0,0,0,0]) 19 else if m = 18 then .arc 9 else if m = 19 then .maximal else if m = 24 then .arc 37 else if m = 26 then .maximal else .small
  checked := by decide +kernel

def plan_07 : ProperPlan (rootClassifier 7) where
  verdict := fun m => if m = 1 then .small else if m = 2 then .small else if m = 3 then .arc 26 else if m = 4 then .small else if m = 6 then .arc 7 else .small
  checked := by decide +kernel

def plan_08 : ProperPlan (rootClassifier 8) where
  verdict := fun m => if m = 1 then .small else if m = 2 then .small else if m = 3 then .arc 32 else if m = 4 then .small else if m = 6 then .arc 8 else if m = 8 then .small else if m = 10 then .arc 10 else if m = 12 then .arc 56 else if m = 14 then .maximal else .small
  checked := by decide +kernel

def plan_09 : ProperPlan (rootClassifier 9) where
  verdict := fun m => if m = 1 then .small else .small
  checked := by decide +kernel

def plan_10 : ProperPlan (rootClassifier 10) where
  verdict := fun m => if m = 1 then .small else if m = 2 then .small else if m = 3 then .arc 35 else .small
  checked := by decide +kernel

def plan_11 : ProperPlan (rootClassifier 11) where
  verdict := fun m => if m = 1 then .small else if m = 2 then .small else if m = 3 then .absorbed (37,![0,0,0,0]) 7 else if m = 4 then .small else if m = 5 then .arc 38 else if m = 6 then .arc 57 else if m = 7 then .maximal else .small
  checked := by decide +kernel

def properPlan : (r : Fin 12) → ProperPlan (rootClassifier r)
  | ⟨0,_⟩ => plan_00
  | ⟨1,_⟩ => plan_01
  | ⟨2,_⟩ => plan_02
  | ⟨3,_⟩ => plan_03
  | ⟨4,_⟩ => plan_04
  | ⟨5,_⟩ => plan_05
  | ⟨6,_⟩ => plan_06
  | ⟨7,_⟩ => plan_07
  | ⟨8,_⟩ => plan_08
  | ⟨9,_⟩ => plan_09
  | ⟨10,_⟩ => plan_10
  | ⟨11,_⟩ => plan_11
  | ⟨n+12,h⟩ => False.elim (by omega)

def properExactMasks : Fin 12 → List ℕ := ![[5,6,7],[3],[],[3,6,10,12,14],[3,6],[3,10,12,15,18,19,24,26],[3,10,12,15,18,19,24,26],[3,6],[3,6,10,12,14],[],[3],[5,6,7]]
def rejectedProperMasks : Fin 12 → List ℕ := ![[3],[],[],[],[],[5,6,7,9,11,13,14,17],[5,6,7,9,11,13,14,17],[],[],[],[],[3]]

theorem masks_binding : ∀ (r : Fin 12) (m : Fin 32),
    (properPlan r).accepts (rootClassifier r) m.val = true ↔ m.val ∈ properExactMasks r := by
  decide +kernel

theorem seed_length_bound : ∀ r : Fin 12, (rootCover r).members.length ≤ 5 := by
  decide +kernel

theorem proper_exact_total : (List.finRange 12).foldl
    (fun n r => n + (properExactMasks r).length) 0 = 38 := by decide +kernel

theorem rejected_proper_total : (List.finRange 12).foldl
    (fun n r => n + (rejectedProperMasks r).length) 0 = 18 := by decide +kernel

end RauzyN4.Coloured.Common.Cofaces.ExactStrata.Seed
