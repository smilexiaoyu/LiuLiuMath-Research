import RauzyN4.ColouredArcHomotopies

/-! Exact child/parent and point equations. These propositions are not topology assumptions. -/
noncomputable section
namespace RauzyN4.Coloured.Common.ParentData
open Data FiniteData OccurrenceData
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
def childRow : ParentId → Fin 5 → RowId := ![![0,0,0,0,0],![1,2,1,1,1],![4,6,4,4,4],![7,9,11,12,14],![15,15,15,15,15],![16,17,16,16,16],![18,19,20,18,18],![22,22,22,22,22],![24,25,27,28,24],![29,29,29,29,29],![31,31,31,31,31],![32,32,32,32,32],![34,34,34,34,34],![35,36,35,35,35],![39,40,39,39,39],![42,43,44,42,42],![47,47,47,47,47],![48,48,48,48,48],![49,49,49,49,49],![52,52,52,52,52],![53,53,53,53,53],![54,54,54,54,54],![56,57,58,56,56],![59,60,59,59,59],![63,63,63,63,63],![64,64,64,64,64],![65,65,65,65,65],![67,67,67,67,67],![70,70,70,70,70],![72,72,72,72,72],![74,74,74,74,74],![76,76,76,76,76],![77,78,79,77,77],![80,81,80,80,80],![83,83,83,83,83],![86,86,86,86,86],![87,87,87,87,87],![89,90,91,89,89]]
def childParent : ParentId → Fin 5 → ParentId := ![![3,3,3,3,3],![4,18,4,4,4],![5,29,5,5,5],![6,7,19,20,35],![8,8,8,8,8],![9,21,9,9,9],![10,11,30,10,10],![12,12,12,12,12],![13,14,31,36,13],![15,15,15,15,15],![22,22,22,22,22],![23,23,23,23,23],![24,24,24,24,24],![25,32,25,25,25],![26,33,26,26,26],![27,34,37,27,27],![0,0,0,0,0],![1,1,1,1,1],![6,6,6,6,6],![10,10,10,10,10],![11,11,11,11,11],![13,13,13,13,13],![27,34,37,27,27],![25,32,25,25,25],![22,22,22,22,22],![13,13,13,13,13],![10,10,10,10,10],![6,6,6,6,6],![16,16,16,16,16],![19,19,19,19,19],![22,22,22,22,22],![25,25,25,25,25],![14,31,36,14,14],![11,30,11,11,11],![19,19,19,19,19],![30,30,30,30,30],![32,32,32,32,32],![7,20,35,7,7]]
def previous : ParentId → Fin 4 → Fin 5 := ![![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,1,0,0],![0,0,0,0],![0,1,1,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]]
def joinNum : ParentId → Fin 4 → Z4 := ![![![-1,-1,-1,2],![-1,-1,-1,2],![-1,-1,-1,2],![-1,-1,-1,2]],![![-2,-2,-2,1],![-1,-1,-1,2],![-1,-1,-1,2],![-1,-1,-1,2]],![![-2,-2,-2,1],![-1,-1,-1,2],![-1,-1,-1,2],![-1,-1,-1,2]],![![-2,-2,1,-2],![-2,-2,1,-2],![-2,-2,1,-2],![1,1,1,-2]],![![-1,-1,2,-1],![-1,-1,2,-1],![-1,-1,2,-1],![-1,-1,2,-1]],![![-2,-2,1,-2],![-1,-1,2,-1],![-1,-1,2,-1],![-1,-1,2,-1]],![![-2,1,-2,-2],![2,2,-1,-1],![-1,2,-1,-1],![-1,2,-1,-1]],![![2,2,-1,2],![2,2,-1,2],![2,2,-1,2],![2,2,-1,2]],![![-2,1,-2,-2],![2,2,-1,-1],![-5,-2,-2,-2],![-1,2,-1,-1]],![![-1,2,-1,-1],![-1,2,-1,-1],![-1,2,-1,-1],![-1,2,-1,-1]],![![2,-1,-1,-1],![2,-1,-1,-1],![2,-1,-1,-1],![2,-1,-1,-1]],![![2,-1,-1,2],![2,-1,-1,2],![2,-1,-1,2],![2,-1,-1,2]],![![2,-1,2,-1],![2,-1,2,-1],![2,-1,2,-1],![2,-1,2,-1]],![![-2,-2,-2,-2],![2,-1,-1,-1],![2,-1,-1,-1],![2,-1,-1,-1]],![![-2,-2,-2,1],![2,-1,-1,2],![2,-1,-1,2],![2,-1,-1,2]],![![-2,-2,-2,-2],![-2,-2,-2,-2],![2,-1,-1,-1],![2,-1,-1,-1]],![![-1,-1,-1,2],![-1,-1,-1,2],![-1,-1,-1,2],![-1,-1,-1,2]],![![-1,-1,-1,2],![-1,-1,-1,2],![-1,-1,-1,2],![-1,-1,-1,2]],![![-1,-1,2,2],![-1,-1,2,2],![-1,-1,2,2],![-1,-1,2,2]],![![-1,2,-1,2],![-1,2,-1,2],![-1,2,-1,2],![-1,2,-1,2]],![![2,2,-1,2],![2,2,-1,2],![2,2,-1,2],![2,2,-1,2]],![![-1,2,-1,2],![-1,2,-1,2],![-1,2,-1,2],![-1,2,-1,2]],![![-5,-2,-2,4],![-5,-2,-2,4],![-1,-1,-1,5],![-1,-1,-1,5]],![![-5,-2,1,1],![-1,-1,2,2],![-1,-1,2,2],![-1,-1,2,2]],![![-1,2,-1,2],![-1,2,-1,2],![-1,2,-1,2],![-1,2,-1,2]],![![-1,-1,-1,5],![-1,-1,-1,5],![-1,-1,-1,5],![-1,-1,-1,5]],![![-1,-1,2,2],![-1,-1,2,2],![-1,-1,2,2],![-1,-1,2,2]],![![-1,-1,-1,5],![-1,-1,-1,5],![-1,-1,-1,5],![-1,-1,-1,5]],![![-1,-1,-1,2],![-1,-1,-1,2],![-1,-1,-1,2],![-1,-1,-1,2]],![![2,-1,2,2],![2,-1,2,2],![2,-1,2,2],![2,-1,2,2]],![![2,-1,-1,2],![2,-1,-1,2],![2,-1,-1,2],![2,-1,-1,2]],![![2,-1,-1,2],![2,-1,-1,2],![2,-1,-1,2],![2,-1,-1,2]],![![2,-1,-1,5],![-5,-5,-2,4],![-5,-5,-2,4],![-5,-5,-2,4]],![![2,-1,2,2],![2,-1,2,2],![2,-1,2,2],![2,-1,2,2]],![![2,-1,-1,5],![2,-1,-1,5],![2,-1,-1,5],![2,-1,-1,5]],![![2,2,-1,2],![2,2,-1,2],![2,2,-1,2],![2,2,-1,2]],![![-8,-5,-5,1],![-8,-5,-5,1],![-8,-5,-5,1],![-8,-5,-5,1]],![![5,2,-1,5],![5,2,-1,5],![5,2,-1,5],![5,2,-1,5]]]
def joinLeftSlots : ParentId → Fin 4 → List BankId := ![![[1,0],[1,0],[1,0],[1,0]],![[24,31],[1,5],[1,5],[1,5]],![[24,29],[1,6],[1,6],[1,6]],![[8,24],[8,24],[8,24],[49,41]],![[2,0],[2,0],[2,0],[2,0]],![[8,31],[2,5],[2,5],[2,5]],![[16,8],[21,14],[3,2],[3,2]],![[13,14],[13,14],[13,14],[13,14]],![[16,24],[21,22],[23,25],[3,1]],![[3,0],[3,0],[3,0],[3,0]],![[4,3],[4,3],[4,3],[4,3]],![[22,3],[22,3],[22,3],[22,3]],![[14,3],[14,3],[14,3],[14,3]],![[31,26],[4,2],[4,2],[4,2]],![[11,26],[22,2],[22,2],[22,2]],![[31,39],[31,39],[4,1],[4,1]],![[0,5],[0,5],[0,5],[0,5]],![[0,6],[0,6],[0,6],[0,6]],![[2,1],[2,1],[2,1],[2,1]],![[3,2],[3,2],[3,2],[3,2]],![[21,14],[21,14],[21,14],[21,14]],![[3,1],[3,1],[3,1],[3,1]],![[39,31],[39,31],[1,4],[1,4]],![[26,31],[2,4],[2,4],[2,4]],![[3,4],[3,4],[3,4],[3,4]],![[1,3],[1,3],[1,3],[1,3]],![[2,3],[2,3],[2,3],[2,3]],![[1,2],[1,2],[1,2],[1,2]],![[5,6],[5,6],[5,6],[5,6]],![[14,22],[14,22],[14,22],[14,22]],![[4,3],[4,3],[4,3],[4,3]],![[4,2],[4,2],[4,2],[4,2]],![[22,21],[25,23],[25,23],[25,23]],![[14,21],[14,21],[14,21],[14,21]],![[22,14],[22,14],[22,14],[22,14]],![[34,14],[34,14],[34,14],[34,14]],![[36,37],[36,37],[36,37],[36,37]],![[15,12],[15,12],[15,12],[15,12]]]
def joinRightSlots : ParentId → Fin 4 → List BankId := ![![[1,0],[1,0],[1,0],[1,0]],![[11,31],[1,5],[1,5],[1,5]],![[27,29],[1,6],[1,6],[1,6]],![[8,27],[28,11],[28,27],[40,35]],![[2,0],[2,0],[2,0],[2,0]],![[28,31],[2,5],[2,5],[2,5]],![[16,28],[34,14],[3,2],[3,2]],![[13,14],[13,14],[13,14],[13,14]],![[16,11],[34,22],[50,25],[3,1]],![[3,0],[3,0],[3,0],[3,0]],![[4,3],[4,3],[4,3],[4,3]],![[22,3],[22,3],[22,3],[22,3]],![[14,3],[14,3],[14,3],[14,3]],![[29,26],[4,2],[4,2],[4,2]],![[27,26],[22,2],[22,2],[22,2]],![[29,39],[45,39],[4,1],[4,1]],![[0,5],[0,5],[0,5],[0,5]],![[0,6],[0,6],[0,6],[0,6]],![[2,1],[2,1],[2,1],[2,1]],![[3,2],[3,2],[3,2],[3,2]],![[21,14],[21,14],[21,14],[21,14]],![[3,1],[3,1],[3,1],[3,1]],![[39,29],[39,45],[1,4],[1,4]],![[26,29],[2,4],[2,4],[2,4]],![[3,4],[3,4],[3,4],[3,4]],![[1,3],[1,3],[1,3],[1,3]],![[2,3],[2,3],[2,3],[2,3]],![[1,2],[1,2],[1,2],[1,2]],![[5,6],[5,6],[5,6],[5,6]],![[14,22],[14,22],[14,22],[14,22]],![[4,3],[4,3],[4,3],[4,3]],![[4,2],[4,2],[4,2],[4,2]],![[22,34],[25,50],[25,23],[25,23]],![[14,34],[14,21],[14,21],[14,21]],![[22,14],[22,14],[22,14],[22,14]],![[34,14],[34,14],[34,14],[34,14]],![[36,37],[36,37],[36,37],[36,37]],![[15,30],[15,42],[15,12],[15,12]]]
def MembershipCertificate (L : Family) (p : Z4) (bs : List BankId) : Prop :=
  List.Forall₂ (fun q b => bankColour b=q.1 ∧ bankNum b=p-(3:ℤ) • q.2) L bs
instance (L : Family) (p : Z4) (bs : List BankId) : Decidable (MembershipCertificate L p bs) := by unfold MembershipCertificate; infer_instance
def ChildChecks (p : ParentId) : Prop :=
  (∀ k : Fin 5,childRow p k ∈ outgoing (parentId p) ∧ rowTarget (childRow p k)=parentId (childParent p k)) ∧
  (∀ k : Fin 4,(previous p k).val < k.val+1 ∧
    MembershipCertificate (rowRaw (childRow p (previous p k))) (joinNum p k) (joinLeftSlots p k) ∧
    MembershipCertificate (rowRaw (childRow p k.succ)) (joinNum p k) (joinRightSlots p k))
instance (p : ParentId) : Decidable (ChildChecks p) := by unfold ChildChecks; infer_instance
private theorem child_00 : ChildChecks 0 := by decide
private theorem child_01 : ChildChecks 1 := by decide
private theorem child_02 : ChildChecks 2 := by decide
private theorem child_03 : ChildChecks 3 := by decide
private theorem child_04 : ChildChecks 4 := by decide
private theorem child_05 : ChildChecks 5 := by decide
private theorem child_06 : ChildChecks 6 := by decide
private theorem child_07 : ChildChecks 7 := by decide
private theorem child_08 : ChildChecks 8 := by decide
private theorem child_09 : ChildChecks 9 := by decide
private theorem child_10 : ChildChecks 10 := by decide
private theorem child_11 : ChildChecks 11 := by decide
private theorem child_12 : ChildChecks 12 := by decide
private theorem child_13 : ChildChecks 13 := by decide
private theorem child_14 : ChildChecks 14 := by decide
private theorem child_15 : ChildChecks 15 := by decide
private theorem child_16 : ChildChecks 16 := by decide
private theorem child_17 : ChildChecks 17 := by decide
private theorem child_18 : ChildChecks 18 := by decide
private theorem child_19 : ChildChecks 19 := by decide
private theorem child_20 : ChildChecks 20 := by decide
private theorem child_21 : ChildChecks 21 := by decide
private theorem child_22 : ChildChecks 22 := by decide
private theorem child_23 : ChildChecks 23 := by decide
private theorem child_24 : ChildChecks 24 := by decide
private theorem child_25 : ChildChecks 25 := by decide
private theorem child_26 : ChildChecks 26 := by decide
private theorem child_27 : ChildChecks 27 := by decide
private theorem child_28 : ChildChecks 28 := by decide
private theorem child_29 : ChildChecks 29 := by decide
private theorem child_30 : ChildChecks 30 := by decide
private theorem child_31 : ChildChecks 31 := by decide
private theorem child_32 : ChildChecks 32 := by decide
private theorem child_33 : ChildChecks 33 := by decide
private theorem child_34 : ChildChecks 34 := by decide
private theorem child_35 : ChildChecks 35 := by decide
private theorem child_36 : ChildChecks 36 := by decide
private theorem child_37 : ChildChecks 37 := by decide
theorem child_checks (p : ParentId) : ChildChecks p := by
  fin_cases p
  · exact child_00
  · exact child_01
  · exact child_02
  · exact child_03
  · exact child_04
  · exact child_05
  · exact child_06
  · exact child_07
  · exact child_08
  · exact child_09
  · exact child_10
  · exact child_11
  · exact child_12
  · exact child_13
  · exact child_14
  · exact child_15
  · exact child_16
  · exact child_17
  · exact child_18
  · exact child_19
  · exact child_20
  · exact child_21
  · exact child_22
  · exact child_23
  · exact child_24
  · exact child_25
  · exact child_26
  · exact child_27
  · exact child_28
  · exact child_29
  · exact child_30
  · exact child_31
  · exact child_32
  · exact child_33
  · exact child_34
  · exact child_35
  · exact child_36
  · exact child_37
abbrev ExitId := Fin 14
def exitParent : ExitId → ParentId := ![1,2,3,3,3,7,8,13,14,14,23,27,27,34]
def exitRow : ExitId → RowId := ![3,5,8,10,13,23,26,37,38,38,61,68,69,82]
def exitNum : ExitId → Z4 := ![![-2,-2,-2,1],![-2,-2,-2,1],![-2,-2,1,-2],![-2,-2,1,-2],![1,1,1,-2],![1,1,-2,1],![-2,1,-2,-2],![-2,-2,-2,-2],![-2,-2,-2,1],![1,1,-2,1],![-2,-2,-2,-2],![-2,-2,1,-2],![1,1,1,-2],![-2,-2,1,-2]]
def exitChild : ExitId → Fin 5 := ![0,0,0,0,0,0,0,0,0,1,0,0,0,0]
def exitPreNum : ExitId → Z4 := ![![-2,-2,-2,1],![-2,-2,-2,1],![-2,-2,1,-2],![-2,-2,1,-2],![1,1,1,-2],![1,1,-2,1],![-2,1,-2,-2],![-2,-2,-2,-2],![-2,-2,-2,1],![1,1,-2,1],![-2,-2,-2,-2],![-2,-2,1,-2],![1,1,1,-2],![-2,-2,1,-2]]
def exitSlots : ExitId → List BankId := ![[24,31],[24,29],[8,24],[8,24],[49,41],[41,10],[16,24],[31,26],[11,26],[35,19],[31,26],[8,24],[49,41],[28,11]]
theorem exit_checks : ∀ i : ExitId,
 MembershipCertificate (config (rowTarget (childRow (exitParent i) (exitChild i)))) (exitPreNum i) (exitSlots i) ∧
 (3:ℤ) • integerM (rowShift (exitRow i))+integerM (exitNum i)=
 (3:ℤ) • integerM (rowShift (childRow (exitParent i) (exitChild i)))+integerM (exitPreNum i) := by decide
def Complete (p : ParentId) : Prop := ∀ e ∈ outgoing (parentId p),rank (rowTarget e)=0 →
 (∃ k : Fin 5,childRow p k=e) ∨ (rowTarget e ∈ finiteIds ∧
   ∀ a ∈ finiteNumerators (rowTarget e),∃ i : ExitId,exitParent i=p ∧ exitRow i=e ∧ exitNum i=a)
instance (p : ParentId) : Decidable (Complete p) := by unfold Complete; infer_instance
private theorem complete_00 : Complete 0 := by decide
private theorem complete_01 : Complete 1 := by decide
private theorem complete_02 : Complete 2 := by decide
private theorem complete_03 : Complete 3 := by decide
private theorem complete_04 : Complete 4 := by decide
private theorem complete_05 : Complete 5 := by decide
private theorem complete_06 : Complete 6 := by decide
private theorem complete_07 : Complete 7 := by decide
private theorem complete_08 : Complete 8 := by decide
private theorem complete_09 : Complete 9 := by decide
private theorem complete_10 : Complete 10 := by decide
private theorem complete_11 : Complete 11 := by decide
private theorem complete_12 : Complete 12 := by decide
private theorem complete_13 : Complete 13 := by decide
private theorem complete_14 : Complete 14 := by decide
private theorem complete_15 : Complete 15 := by decide
private theorem complete_16 : Complete 16 := by decide
private theorem complete_17 : Complete 17 := by decide
private theorem complete_18 : Complete 18 := by decide
private theorem complete_19 : Complete 19 := by decide
private theorem complete_20 : Complete 20 := by decide
private theorem complete_21 : Complete 21 := by decide
private theorem complete_22 : Complete 22 := by decide
private theorem complete_23 : Complete 23 := by decide
private theorem complete_24 : Complete 24 := by decide
private theorem complete_25 : Complete 25 := by decide
private theorem complete_26 : Complete 26 := by decide
private theorem complete_27 : Complete 27 := by decide
private theorem complete_28 : Complete 28 := by decide
private theorem complete_29 : Complete 29 := by decide
private theorem complete_30 : Complete 30 := by decide
private theorem complete_31 : Complete 31 := by decide
private theorem complete_32 : Complete 32 := by decide
private theorem complete_33 : Complete 33 := by decide
private theorem complete_34 : Complete 34 := by decide
private theorem complete_35 : Complete 35 := by decide
private theorem complete_36 : Complete 36 := by decide
private theorem complete_37 : Complete 37 := by decide
theorem complete (p : ParentId) : Complete p := by
  fin_cases p
  · exact complete_00
  · exact complete_01
  · exact complete_02
  · exact complete_03
  · exact complete_04
  · exact complete_05
  · exact complete_06
  · exact complete_07
  · exact complete_08
  · exact complete_09
  · exact complete_10
  · exact complete_11
  · exact complete_12
  · exact complete_13
  · exact complete_14
  · exact complete_15
  · exact complete_16
  · exact complete_17
  · exact complete_18
  · exact complete_19
  · exact complete_20
  · exact complete_21
  · exact complete_22
  · exact complete_23
  · exact complete_24
  · exact complete_25
  · exact complete_26
  · exact complete_27
  · exact complete_28
  · exact complete_29
  · exact complete_30
  · exact complete_31
  · exact complete_32
  · exact complete_33
  · exact complete_34
  · exact complete_35
  · exact complete_36
  · exact complete_37
theorem parents_live : ∀ p : ParentId,rank (parentId p)=0 := by decide
theorem origin_exists : ∀ p : ParentId,∃ c : Colour,(c,0) ∈ config (parentId p) := by decide
end RauzyN4.Coloured.Common.ParentData
