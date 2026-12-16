import RauzyN4.RootArcs
import RauzyN4.FourArcCircle

/-! Exact finite bindings for twelve ORIGINAL four-arc perimeter cycles. -/
noncomputable section
open Set
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three
namespace RauzyN4
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def perimeterArc : Fin 12 → Fin 4 → Fin 24 := ![![2,0,1,3],![5,0,4,6],![7,1,4,8],![2,9,11,10],![5,9,13,12],![3,14,15,10],![6,16,17,12],![7,14,19,18],![8,16,20,18],![21,11,13,22],![21,15,19,23],![22,17,20,23]]

def perimeterReverse : Fin 12 → Fin 4 → Bool := ![![false,false,true,true],![false,false,true,true],![false,false,true,true],![false,false,true,true],![false,false,true,true],![false,false,true,true],![false,false,true,true],![false,false,true,true],![false,false,true,true],![false,false,true,true],![false,false,true,true],![false,false,true,true]]

def perimeterMask : Fin 12 → Fin 4 → Mask := ![![![false,false,false,true],![false,false,true,true],![false,true,true,true],![false,true,false,true]],![![false,false,true,false],![false,false,true,true],![false,true,true,true],![false,true,true,false]],![![false,true,false,false],![false,true,false,true],![false,true,true,true],![false,true,true,false]],![![false,false,false,true],![false,false,true,true],![true,false,true,true],![true,false,false,true]],![![false,false,true,false],![false,false,true,true],![true,false,true,true],![true,false,true,false]],![![false,false,false,true],![false,true,false,true],![true,true,false,true],![true,false,false,true]],![![false,false,true,false],![false,true,true,false],![true,true,true,false],![true,false,true,false]],![![false,true,false,false],![false,true,false,true],![true,true,false,true],![true,true,false,false]],![![false,true,false,false],![false,true,true,false],![true,true,true,false],![true,true,false,false]],![![true,false,false,false],![true,false,false,true],![true,false,true,true],![true,false,true,false]],![![true,false,false,false],![true,false,false,true],![true,true,false,true],![true,true,false,false]],![![true,false,false,false],![true,false,true,false],![true,true,true,false],![true,true,false,false]]]

def endpointSwitch (b : Bool) (k : Fin 2) : Fin 2 := if b then 1-k else k

theorem perimeter_start_binding : ∀ r k,
    rootArcEndMask (perimeterArc r k) (endpointSwitch (perimeterReverse r k) 0)=perimeterMask r k := by decide

theorem perimeter_end_binding : ∀ r k,
    rootArcEndMask (perimeterArc r k) (endpointSwitch (perimeterReverse r k) 1)=perimeterMask r (FourArcCircle.next k) := by decide

theorem perimeter_contains_root : ∀ r k,r ∈ rootArcFamily (perimeterArc r k) := by decide

theorem perimeter_masks_nontrivial : ∀ r k,perimeterMask r k ∈ nontrivialPeriods := by decide

theorem perimeter_adjacent_union : ∀ r k,
    rootArcFamily (perimeterArc r k) ∪ rootArcFamily (perimeterArc r (FourArcCircle.next k)) ∈ allowedRootFamilies ∧
    (rootArcFamily (perimeterArc r k) ∪ rootArcFamily (perimeterArc r (FourArcCircle.next k))).card=3 := by decide

theorem perimeter_opposite_union : ∀ r k j,k ≠ j → j ≠ FourArcCircle.next k → k ≠ FourArcCircle.next j →
    rootArcFamily (perimeterArc r k) ∪ rootArcFamily (perimeterArc r j) ∉ allowedRootFamilies := by decide

theorem perimeter_covers_arcs : ∀ r i,r ∈ rootArcFamily i → ∃ k : Fin 4,perimeterArc r k=i := by decide

theorem point_pair_on_perimeter : ∀ r j : Fin 12,r ≠ j → ({r,j} : Finset (Fin 12)) ∈ pointRootFamilies →
    ∃ k : Fin 4,topMask (rootFamily {r,j})=perimeterMask r k := by decide

theorem perimeter_two_roots : ∀ r k,∃ j : Fin 12,j ≠ r ∧ rootArcFamily (perimeterArc r k)={r,j} := by decide

theorem balanced_perimeter_vertices : ∀ q ∈ sixBalanced,∀ r : Fin 12,
    rootAt r ∈ periodicStar (positiveMask q) → ∃ k : Fin 4,positiveMask q=perimeterMask r k := by
  intro q hq
  simp only [sixBalanced,Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

end RauzyN4
