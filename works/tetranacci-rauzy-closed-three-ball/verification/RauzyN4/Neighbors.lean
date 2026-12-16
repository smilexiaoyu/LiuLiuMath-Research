import RauzyN4.Periodic

/-! Complete ORIGINAL A3 neighbour classification. The upper direction ranges
over the entire integer lattice. Every lower-direction witness is a proved
full infinite periodic code. No contact topology is assumed here. -/
noncomputable section
open Set
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three
namespace RauzyN4

instance isA3Decidable (q : Z4) : Decidable (IsA3 q) := by unfold IsA3; infer_instance
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def translatedTile (q : Z4) : Set R4 := {x | x-latticeVec q ∈ originalTile}

def Contact (q : Z4) : Prop := ∃ x ∈ originalTile, ∃ y ∈ originalTile, x-y=latticeVec q

def Neighbor (q : Z4) : Prop := IsA3 q ∧ q ≠ 0 ∧ Contact q

def eighteenShifts : Finset Z4 := {![-1,-1,1,1],![-1,0,0,1],![-1,0,1,0],![-1,1,-1,1],![-1,1,0,0],![-1,1,1,-1],![0,-1,0,1],![0,-1,1,0],![0,0,-1,1],![0,0,1,-1],![0,1,-1,0],![0,1,0,-1],![1,-1,-1,1],![1,-1,0,0],![1,-1,1,-1],![1,0,-1,0],![1,0,0,-1],![1,1,-1,-1]}

def twelveRoots : Finset Z4 := {![-1,0,0,1],![-1,0,1,0],![-1,1,0,0],![0,-1,0,1],![0,-1,1,0],![0,0,-1,1],![0,0,1,-1],![0,1,-1,0],![0,1,0,-1],![1,-1,0,0],![1,0,-1,0],![1,0,0,-1]}

def sixBalanced : Finset Z4 := {![-1,-1,1,1],![-1,1,-1,1],![-1,1,1,-1],![1,-1,-1,1],![1,-1,1,-1],![1,1,-1,-1]}

theorem eighteenShifts_card : eighteenShifts.card=18 := by decide
theorem twelveRoots_card : twelveRoots.card=12 := by decide
theorem sixBalanced_card : sixBalanced.card=6 := by decide

theorem shifts_split : eighteenShifts=twelveRoots ∪ sixBalanced ∧ Disjoint twelveRoots sixBalanced := by decide

theorem vec4_ext_iff (a c : Z4) : a=c ↔ a 0=c 0 ∧ a 1=c 1 ∧ a 2=c 2 ∧ a 3=c 3 := by
  constructor
  · intro h
    simp [h]
  · rintro ⟨h0,h1,h2,h3⟩
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3

theorem contact_coordinate_bound {q : Z4} (hc : Contact q) (i : Fin 4) :
    -1 ≤ q i ∧ q i ≤ 1 := by
  obtain ⟨x,hx,y,hy,he⟩ := hc
  have h := originalTile_coordinate_oscillation hx hy i
  have hei : x i-y i=(q i : ℝ) := congrFun he i
  rw [hei] at h
  have hh := abs_lt.mp h
  have hl : (-2 : ℤ)<q i := by exact_mod_cast hh.1
  have hu : q i<(2 : ℤ) := by exact_mod_cast hh.2
  omega

def cubeVec (t : Fin 4 → Fin 3) : Z4 := fun i => (t i).val-1

theorem cube_classification : ∀ t : Fin 4 → Fin 3,
    IsA3 (cubeVec t) → cubeVec t ≠ 0 → cubeVec t ∈ eighteenShifts := by decide

theorem neighbor_mem_eighteen {q : Z4} (hq : Neighbor q) : q ∈ eighteenShifts := by
  let t : Fin 4 → Fin 3 := fun i => ⟨Int.toNat (q i+1),by
    have hb := contact_coordinate_bound hq.2.2 i
    omega⟩
  have he : cubeVec t=q := by
    funext i
    have hb := contact_coordinate_bound hq.2.2 i
    change (Int.toNat (q i+1) : ℤ)-1=q i
    omega
  rw [← he]
  exact cube_classification t (he ▸ hq.1) (he ▸ hq.2.1)

theorem eighteen_a3_ne_zero {q : Z4} (hq : q ∈ eighteenShifts) : IsA3 q ∧ q ≠ 0 := by
  simp only [eighteenShifts,Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem shift_contact_0 : Contact (![-1,-1,1,1]) := by
  refine ⟨periodicPoint (![false,false,true,true]),periodicPoint_mem_tile _ (by decide),
    periodicPoint (![true,true,false,false]),periodicPoint_mem_tile _ (by decide),?_⟩
  rw [periodicPoint_difference _ _ (by norm_num [total,bitVector])]
  ext i
  fin_cases i <;> norm_num [bitVector,latticeVec]

theorem shift_contact_1 : Contact (![-1,0,0,1]) := by
  refine ⟨periodicPoint (![false,false,false,true]),periodicPoint_mem_tile _ (by decide),
    periodicPoint (![true,false,false,false]),periodicPoint_mem_tile _ (by decide),?_⟩
  rw [periodicPoint_difference _ _ (by norm_num [total,bitVector])]
  ext i
  fin_cases i <;> norm_num [bitVector,latticeVec]

theorem shift_contact_2 : Contact (![-1,0,1,0]) := by
  refine ⟨periodicPoint (![false,false,true,false]),periodicPoint_mem_tile _ (by decide),
    periodicPoint (![true,false,false,false]),periodicPoint_mem_tile _ (by decide),?_⟩
  rw [periodicPoint_difference _ _ (by norm_num [total,bitVector])]
  ext i
  fin_cases i <;> norm_num [bitVector,latticeVec]

theorem shift_contact_3 : Contact (![-1,1,-1,1]) := by
  refine ⟨periodicPoint (![false,true,false,true]),periodicPoint_mem_tile _ (by decide),
    periodicPoint (![true,false,true,false]),periodicPoint_mem_tile _ (by decide),?_⟩
  rw [periodicPoint_difference _ _ (by norm_num [total,bitVector])]
  ext i
  fin_cases i <;> norm_num [bitVector,latticeVec]

theorem shift_contact_4 : Contact (![-1,1,0,0]) := by
  refine ⟨periodicPoint (![false,true,false,false]),periodicPoint_mem_tile _ (by decide),
    periodicPoint (![true,false,false,false]),periodicPoint_mem_tile _ (by decide),?_⟩
  rw [periodicPoint_difference _ _ (by norm_num [total,bitVector])]
  ext i
  fin_cases i <;> norm_num [bitVector,latticeVec]

theorem shift_contact_5 : Contact (![-1,1,1,-1]) := by
  refine ⟨periodicPoint (![false,true,true,false]),periodicPoint_mem_tile _ (by decide),
    periodicPoint (![true,false,false,true]),periodicPoint_mem_tile _ (by decide),?_⟩
  rw [periodicPoint_difference _ _ (by norm_num [total,bitVector])]
  ext i
  fin_cases i <;> norm_num [bitVector,latticeVec]

theorem shift_contact_6 : Contact (![0,-1,0,1]) := by
  refine ⟨periodicPoint (![false,false,false,true]),periodicPoint_mem_tile _ (by decide),
    periodicPoint (![false,true,false,false]),periodicPoint_mem_tile _ (by decide),?_⟩
  rw [periodicPoint_difference _ _ (by norm_num [total,bitVector])]
  ext i
  fin_cases i <;> norm_num [bitVector,latticeVec]

theorem shift_contact_7 : Contact (![0,-1,1,0]) := by
  refine ⟨periodicPoint (![false,false,true,false]),periodicPoint_mem_tile _ (by decide),
    periodicPoint (![false,true,false,false]),periodicPoint_mem_tile _ (by decide),?_⟩
  rw [periodicPoint_difference _ _ (by norm_num [total,bitVector])]
  ext i
  fin_cases i <;> norm_num [bitVector,latticeVec]

theorem shift_contact_8 : Contact (![0,0,-1,1]) := by
  refine ⟨periodicPoint (![false,false,false,true]),periodicPoint_mem_tile _ (by decide),
    periodicPoint (![false,false,true,false]),periodicPoint_mem_tile _ (by decide),?_⟩
  rw [periodicPoint_difference _ _ (by norm_num [total,bitVector])]
  ext i
  fin_cases i <;> norm_num [bitVector,latticeVec]

theorem shift_contact_9 : Contact (![0,0,1,-1]) := by
  refine ⟨periodicPoint (![false,false,true,false]),periodicPoint_mem_tile _ (by decide),
    periodicPoint (![false,false,false,true]),periodicPoint_mem_tile _ (by decide),?_⟩
  rw [periodicPoint_difference _ _ (by norm_num [total,bitVector])]
  ext i
  fin_cases i <;> norm_num [bitVector,latticeVec]

theorem shift_contact_10 : Contact (![0,1,-1,0]) := by
  refine ⟨periodicPoint (![false,true,false,false]),periodicPoint_mem_tile _ (by decide),
    periodicPoint (![false,false,true,false]),periodicPoint_mem_tile _ (by decide),?_⟩
  rw [periodicPoint_difference _ _ (by norm_num [total,bitVector])]
  ext i
  fin_cases i <;> norm_num [bitVector,latticeVec]

theorem shift_contact_11 : Contact (![0,1,0,-1]) := by
  refine ⟨periodicPoint (![false,true,false,false]),periodicPoint_mem_tile _ (by decide),
    periodicPoint (![false,false,false,true]),periodicPoint_mem_tile _ (by decide),?_⟩
  rw [periodicPoint_difference _ _ (by norm_num [total,bitVector])]
  ext i
  fin_cases i <;> norm_num [bitVector,latticeVec]

theorem shift_contact_12 : Contact (![1,-1,-1,1]) := by
  refine ⟨periodicPoint (![true,false,false,true]),periodicPoint_mem_tile _ (by decide),
    periodicPoint (![false,true,true,false]),periodicPoint_mem_tile _ (by decide),?_⟩
  rw [periodicPoint_difference _ _ (by norm_num [total,bitVector])]
  ext i
  fin_cases i <;> norm_num [bitVector,latticeVec]

theorem shift_contact_13 : Contact (![1,-1,0,0]) := by
  refine ⟨periodicPoint (![true,false,false,false]),periodicPoint_mem_tile _ (by decide),
    periodicPoint (![false,true,false,false]),periodicPoint_mem_tile _ (by decide),?_⟩
  rw [periodicPoint_difference _ _ (by norm_num [total,bitVector])]
  ext i
  fin_cases i <;> norm_num [bitVector,latticeVec]

theorem shift_contact_14 : Contact (![1,-1,1,-1]) := by
  refine ⟨periodicPoint (![true,false,true,false]),periodicPoint_mem_tile _ (by decide),
    periodicPoint (![false,true,false,true]),periodicPoint_mem_tile _ (by decide),?_⟩
  rw [periodicPoint_difference _ _ (by norm_num [total,bitVector])]
  ext i
  fin_cases i <;> norm_num [bitVector,latticeVec]

theorem shift_contact_15 : Contact (![1,0,-1,0]) := by
  refine ⟨periodicPoint (![true,false,false,false]),periodicPoint_mem_tile _ (by decide),
    periodicPoint (![false,false,true,false]),periodicPoint_mem_tile _ (by decide),?_⟩
  rw [periodicPoint_difference _ _ (by norm_num [total,bitVector])]
  ext i
  fin_cases i <;> norm_num [bitVector,latticeVec]

theorem shift_contact_16 : Contact (![1,0,0,-1]) := by
  refine ⟨periodicPoint (![true,false,false,false]),periodicPoint_mem_tile _ (by decide),
    periodicPoint (![false,false,false,true]),periodicPoint_mem_tile _ (by decide),?_⟩
  rw [periodicPoint_difference _ _ (by norm_num [total,bitVector])]
  ext i
  fin_cases i <;> norm_num [bitVector,latticeVec]

theorem shift_contact_17 : Contact (![1,1,-1,-1]) := by
  refine ⟨periodicPoint (![true,true,false,false]),periodicPoint_mem_tile _ (by decide),
    periodicPoint (![false,false,true,true]),periodicPoint_mem_tile _ (by decide),?_⟩
  rw [periodicPoint_difference _ _ (by norm_num [total,bitVector])]
  ext i
  fin_cases i <;> norm_num [bitVector,latticeVec]

theorem eighteen_contact {q : Z4} (hq : q ∈ eighteenShifts) : Contact q := by
  simp only [eighteenShifts,Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact shift_contact_0
  · exact shift_contact_1
  · exact shift_contact_2
  · exact shift_contact_3
  · exact shift_contact_4
  · exact shift_contact_5
  · exact shift_contact_6
  · exact shift_contact_7
  · exact shift_contact_8
  · exact shift_contact_9
  · exact shift_contact_10
  · exact shift_contact_11
  · exact shift_contact_12
  · exact shift_contact_13
  · exact shift_contact_14
  · exact shift_contact_15
  · exact shift_contact_16
  · exact shift_contact_17

theorem neighbor_iff_eighteen (q : Z4) : Neighbor q ↔ q ∈ eighteenShifts := by
  constructor
  · exact neighbor_mem_eighteen
  · intro hq
    exact ⟨(eighteen_a3_ne_zero hq).1,(eighteen_a3_ne_zero hq).2,eighteen_contact hq⟩

theorem contact_iff_intersection (q : Z4) :
    Contact q ↔ (originalTile ∩ translatedTile q).Nonempty := by
  constructor
  · rintro ⟨x,hx,y,hy,he⟩
    refine ⟨x,hx,?_⟩
    change x-latticeVec q ∈ originalTile
    rw [← he]
    simpa using hy
  · rintro ⟨x,hx,hy⟩
    refine ⟨x,hx,x-latticeVec q,hy,?_⟩
    abel

/-- Complete nonzero lattice-neighbour equivalence for the original tile. -/
theorem complete_neighbor_classification (q : Z4) :
    (IsA3 q ∧ q ≠ 0 ∧ (originalTile ∩ translatedTile q).Nonempty) ↔ q ∈ eighteenShifts := by
  rw [← contact_iff_intersection]
  exact neighbor_iff_eighteen q

end RauzyN4
