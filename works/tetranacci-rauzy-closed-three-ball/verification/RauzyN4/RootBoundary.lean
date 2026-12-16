import RauzyN4.Boundary

/-! The six extra point contacts are already contained in root contacts.
The original frontier is therefore precisely the union of twelve full root
contacts. No assertion that those twelve sets are disks is smuggled in. -/
noncomputable section
open Set
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three
namespace RauzyN4
set_option maxHeartbeats 4000000

theorem twelveRoots_subset_eighteen : twelveRoots ⊆ eighteenShifts := by decide

theorem balancedPoint_in_root {q : Z4} (hq : q ∈ sixBalanced) :
    ∃ r ∈ twelveRoots,balancedPoint q ∈ translatedTile r := by
  simp only [sixBalanced,Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨![-1,0,1,0],by decide,?_⟩
    have hdiff := periodicPoint_difference (![false,false,true,true]) (![true,false,false,true]) (by norm_num [total,bitVector])
    have hv : bitVector (![false,false,true,true])-bitVector (![true,false,false,true])=latticeVec (![-1,0,1,0]) := by
      ext i
      fin_cases i <;> norm_num [bitVector,latticeVec]
    rw [hv] at hdiff
    have hmask : positiveMask (![-1,-1,1,1])=![false,false,true,true] := by decide
    change periodicPoint (positiveMask (![-1,-1,1,1]))-latticeVec (![-1,0,1,0]) ∈ originalTile
    rw [hmask]
    rw [← hdiff]
    simpa using periodicPoint_mem_tile (![true,false,false,true]) (by decide)
  · refine ⟨![-1,1,0,0],by decide,?_⟩
    have hdiff := periodicPoint_difference (![false,true,false,true]) (![true,false,false,true]) (by norm_num [total,bitVector])
    have hv : bitVector (![false,true,false,true])-bitVector (![true,false,false,true])=latticeVec (![-1,1,0,0]) := by
      ext i
      fin_cases i <;> norm_num [bitVector,latticeVec]
    rw [hv] at hdiff
    have hmask : positiveMask (![-1,1,-1,1])=![false,true,false,true] := by decide
    change periodicPoint (positiveMask (![-1,1,-1,1]))-latticeVec (![-1,1,0,0]) ∈ originalTile
    rw [hmask]
    rw [← hdiff]
    simpa using periodicPoint_mem_tile (![true,false,false,true]) (by decide)
  · refine ⟨![-1,1,0,0],by decide,?_⟩
    have hdiff := periodicPoint_difference (![false,true,true,false]) (![true,false,true,false]) (by norm_num [total,bitVector])
    have hv : bitVector (![false,true,true,false])-bitVector (![true,false,true,false])=latticeVec (![-1,1,0,0]) := by
      ext i
      fin_cases i <;> norm_num [bitVector,latticeVec]
    rw [hv] at hdiff
    have hmask : positiveMask (![-1,1,1,-1])=![false,true,true,false] := by decide
    change periodicPoint (positiveMask (![-1,1,1,-1]))-latticeVec (![-1,1,0,0]) ∈ originalTile
    rw [hmask]
    rw [← hdiff]
    simpa using periodicPoint_mem_tile (![true,false,true,false]) (by decide)
  · refine ⟨![1,-1,0,0],by decide,?_⟩
    have hdiff := periodicPoint_difference (![true,false,false,true]) (![false,true,false,true]) (by norm_num [total,bitVector])
    have hv : bitVector (![true,false,false,true])-bitVector (![false,true,false,true])=latticeVec (![1,-1,0,0]) := by
      ext i
      fin_cases i <;> norm_num [bitVector,latticeVec]
    rw [hv] at hdiff
    have hmask : positiveMask (![1,-1,-1,1])=![true,false,false,true] := by decide
    change periodicPoint (positiveMask (![1,-1,-1,1]))-latticeVec (![1,-1,0,0]) ∈ originalTile
    rw [hmask]
    rw [← hdiff]
    simpa using periodicPoint_mem_tile (![false,true,false,true]) (by decide)
  · refine ⟨![1,-1,0,0],by decide,?_⟩
    have hdiff := periodicPoint_difference (![true,false,true,false]) (![false,true,true,false]) (by norm_num [total,bitVector])
    have hv : bitVector (![true,false,true,false])-bitVector (![false,true,true,false])=latticeVec (![1,-1,0,0]) := by
      ext i
      fin_cases i <;> norm_num [bitVector,latticeVec]
    rw [hv] at hdiff
    have hmask : positiveMask (![1,-1,1,-1])=![true,false,true,false] := by decide
    change periodicPoint (positiveMask (![1,-1,1,-1]))-latticeVec (![1,-1,0,0]) ∈ originalTile
    rw [hmask]
    rw [← hdiff]
    simpa using periodicPoint_mem_tile (![false,true,true,false]) (by decide)
  · refine ⟨![1,0,-1,0],by decide,?_⟩
    have hdiff := periodicPoint_difference (![true,true,false,false]) (![false,true,true,false]) (by norm_num [total,bitVector])
    have hv : bitVector (![true,true,false,false])-bitVector (![false,true,true,false])=latticeVec (![1,0,-1,0]) := by
      ext i
      fin_cases i <;> norm_num [bitVector,latticeVec]
    rw [hv] at hdiff
    have hmask : positiveMask (![1,1,-1,-1])=![true,true,false,false] := by decide
    change periodicPoint (positiveMask (![1,1,-1,-1]))-latticeVec (![1,0,-1,0]) ∈ originalTile
    rw [hmask]
    rw [← hdiff]
    simpa using periodicPoint_mem_tile (![false,true,true,false]) (by decide)

/-- Original relative frontier, covered by the twelve complete root contacts. -/
theorem original_frontier_eq_twelve_contacts :
    frontier (planeTranslate 0)=⋃ q ∈ twelveRoots,planeTranslate 0 ∩ planeTranslate q := by
  rw [original_frontier_eq_eighteen_contacts]
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨q,hq,hx0,hxq⟩ := mem_iUnion₂.mp hx
    have hs := hq
    rw [shifts_split.1,Finset.mem_union] at hs
    rcases hs with hr|hb
    · exact mem_iUnion₂.mpr ⟨q,hr,hx0,hxq⟩
    · have hk : (x : R4) ∈ originalTile := by
        simpa only [planeTranslate,translatedTile_zero,Set.mem_setOf_eq] using hx0
      have hmem : (x : R4) ∈ originalTile ∩ translatedTile q := ⟨hk,hxq⟩
      rw [balanced_contact_eq_singleton hb] at hmem
      have he : (x : R4)=balancedPoint q := hmem
      obtain ⟨r,hr,hxr⟩ := balancedPoint_in_root hb
      apply mem_iUnion₂.mpr
      refine ⟨r,hr,hx0,?_⟩
      change (x : R4) ∈ translatedTile r
      rwa [he]
  · intro x hx
    obtain ⟨q,hq,hx0,hxq⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨q,twelveRoots_subset_eighteen hq,hx0,hxq⟩

end RauzyN4
