import RauzyN4.BinaryNormalization

noncomputable section
open Set
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three
namespace RauzyN4
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

def binaryCarries : Finset Z4 := {![-1,-1,1,1],![-1,0,0,0],![-1,0,0,1],![-1,0,1,-1],![-1,0,1,0],![-1,1,-1,0],![-1,1,-1,1],![-1,1,0,-1],![-1,1,0,0],![-1,1,1,-1],![0,-1,0,0],![0,-1,0,1],![0,-1,1,-1],![0,-1,1,0],![0,-1,1,1],![0,0,-1,0],![0,0,-1,1],![0,0,0,-1],![0,0,0,0],![0,0,0,1],![0,0,1,-1],![0,0,1,0],![0,1,-1,-1],![0,1,-1,0],![0,1,-1,1],![0,1,0,-1],![0,1,0,0],![1,-1,-1,1],![1,-1,0,0],![1,-1,0,1],![1,-1,1,-1],![1,-1,1,0],![1,0,-1,0],![1,0,-1,1],![1,0,0,-1],![1,0,0,0],![1,1,-1,-1]}

theorem binaryCarries_card : binaryCarries.card=37 := by decide

theorem twentyEight_subset_binary : twentyEightCarries ⊆ binaryCarries := by decide

theorem binaryCarries_expansion {q : Z4} (hq : q ∈ binaryCarries) : |expansion (latticeVec q)| ≤ 2 := by
  simp only [binaryCarries,Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [expansion,latticeVec,abs_le] <;> (try constructor) <;>
    linarith only [b_lower,b_upper,b_power2_lower,b_power2_upper,b_power3_lower,b_power3_upper]

end RauzyN4
