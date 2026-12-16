import RauzyN4.R148CarryCoordinates

/-! Frozen input vectors interpreted through the proved integral coordinate
change. These literal tables are extracted from automaton-v2-certificate.json;
no hash is used as a mathematical premise. -/
noncomputable section
open Set
namespace RauzyN4.R148CarryCoordinates
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def archiveCarry : Fin 35 → Z4 := ![![-1,-2,-1,0],![-1,-1,-1,0],![-1,-1,0,-1],![-1,-1,0,0],![-1,0,-1,-1],![-1,0,-1,0],![-1,0,0,-1],![-1,0,0,0],![-1,0,1,0],![0,-1,-1,-1],![0,-1,-1,0],![0,-1,0,-1],![0,-1,0,0],![0,-1,0,1],![0,0,-1,-1],![0,0,-1,0],![0,0,0,-1],![0,0,0,0],![0,0,0,1],![0,0,1,0],![0,0,1,1],![0,1,0,-1],![0,1,0,0],![0,1,0,1],![0,1,1,0],![0,1,1,1],![1,0,-1,0],![1,0,0,0],![1,0,0,1],![1,0,1,0],![1,0,1,1],![1,1,0,0],![1,1,0,1],![1,1,1,0],![1,2,1,0]]

def archiveRoot : Fin 18 → Z4 := ![![-1,-2,-1,0],![-1,-1,-1,0],![-1,-1,0,0],![-1,0,-1,0],![-1,0,0,0],![-1,0,1,0],![0,-1,-1,0],![0,-1,0,0],![0,0,-1,0],![0,0,1,0],![0,1,0,0],![0,1,1,0],![1,0,-1,0],![1,0,0,0],![1,0,1,0],![1,1,0,0],![1,1,1,0],![1,2,1,0]]

theorem archiveCarry_native_mem : ∀ i, toNative (archiveCarry i) ∈ binaryCarries := by decide

theorem archiveRoot_last_zero : ∀ i, archiveRoot i 3=0 := by decide

theorem archiveRoot_native_mem : ∀ i, toNative (archiveRoot i) ∈ eighteenShifts := by decide

theorem archiveRoot_native_range :
    Finset.univ.image (fun i : Fin 18 => toNative (archiveRoot i))=eighteenShifts := by decide

theorem archiveRoot_native_a3_ne_zero (i : Fin 18) :
    IsA3 (toNative (archiveRoot i)) ∧ toNative (archiveRoot i) ≠ 0 :=
  eighteen_a3_ne_zero (archiveRoot_native_mem i)

end RauzyN4.R148CarryCoordinates
