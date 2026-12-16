import RauzyN4.CommonPointData

/-! Four two-point states, eight rejected clique candidates, and exact counts.
These are finite certificates, not a replacement for original-set semantics. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common.FiniteData
open Data
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def doubleId : Fin 4 → StateId := ![20,69,87,231]

def doubleEdgeA : Fin 4 → RowId := ![45,112,146,330]

def doubleEdgeB : Fin 4 → RowId := ![46,113,147,331]

def doubleNumA : Z4 := ![-2,-2,-2,1]

def doubleNumB : Z4 := ![1,1,-2,1]

def rejectedId : Fin 8 → StateId := ![132,207,214,297,340,367,371,419]

def finiteIds : Finset StateId := singletonIds.toFinset ∪ Finset.univ.image doubleId

theorem double_outgoing : ∀ i : Fin 4,outgoing (doubleId i)=[doubleEdgeA i,doubleEdgeB i] := by decide
theorem double_targets_single : ∀ i : Fin 4,rowTarget (doubleEdgeA i) ∈ singletonIds ∧ rowTarget (doubleEdgeB i) ∈ singletonIds := by decide
theorem double_arithmetic : ∀ i : Fin 4,
  doubleNumA=(3:ℤ) • integerM (rowShift (doubleEdgeA i))+integerM (pointNum (rowTarget (doubleEdgeA i))) ∧
  doubleNumB=(3:ℤ) • integerM (rowShift (doubleEdgeB i))+integerM (pointNum (rowTarget (doubleEdgeB i))) := by decide
theorem double_live : ∀ i : Fin 4,rank (doubleId i)=0 := by decide
theorem rejected_positive : ∀ i : Fin 8,0 < rank (rejectedId i) := by decide

theorem rejected_are_pairwise_viable : ∀ i : Fin 8,Viable (config (rejectedId i)) := by
  intro i
  fin_cases i <;> decide

theorem fourfold_or_more_finite : ∀ s : StateId,4 ≤ (config s).length → rank s=0 → s ∈ finiteIds := by
  intro s
  fin_cases s <;> decide

theorem finite_count : finiteIds.card=327 := by decide
theorem finite_by_arity :
  (finiteIds.filter (fun s => (config s).length=2)).card=16 ∧
  (finiteIds.filter (fun s => (config s).length=3)).card=86 ∧
  (finiteIds.filter (fun s => (config s).length=4)).card=154 ∧
  (finiteIds.filter (fun s => (config s).length=5)).card=60 ∧
  (finiteIds.filter (fun s => (config s).length=6)).card=11 := by decide

theorem nonempty_by_arity :
  ((List.finRange 441).filter (fun s => rank s=0 ∧ (config s).length=2)).length=54 ∧
  ((List.finRange 441).filter (fun s => rank s=0 ∧ (config s).length=3)).length=154 ∧
  ((List.finRange 441).filter (fun s => rank s=0 ∧ (config s).length=4)).length=154 ∧
  ((List.finRange 441).filter (fun s => rank s=0 ∧ (config s).length=5)).length=60 ∧
  ((List.finRange 441).filter (fun s => rank s=0 ∧ (config s).length=6)).length=11 := by decide

end RauzyN4.Coloured.Common.FiniteData
