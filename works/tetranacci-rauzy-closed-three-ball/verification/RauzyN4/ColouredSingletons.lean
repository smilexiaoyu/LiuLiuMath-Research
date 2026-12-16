import RauzyN4.ColouredPairKernel

/-! Singleton proofs check every live child, not just one periodic path. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Kernel
set_option maxHeartbeats 4000000

theorem singletonIndex_spec {s : StateId} (hs : IsSingletonState s) :
    singletonId (singletonIndex s)=s := by
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hs
  rw [singletonIndex_correct]

def singletonPoint (k : Fin 38) : R4 := witnessPoint (singletonWitness k)

theorem singletonPoint_mem (k : Fin 38) :
    singletonPoint k ∈ pairSet (state (singletonId k)) := by
  have h := witnessPoint_mem (singletonWitness k)
  rwa [singletonWitness_state] at h

theorem pair_singleton (k : Fin 38) :
    pairSet (state (singletonId k))={singletonPoint k} := by
  let err (j : Fin 38) : Set R4 :=
    (fun x => x-singletonPoint j) '' pairSet (state (singletonId j))
  let W : Set R4 := ⋃ j : Fin 38,err j
  have hW : IsCompact W := isCompact_iUnion (fun j =>
    (pairSet_compact (state (singletonId j))).image (continuous_id.sub continuous_const))
  have hWP : W ⊆ stablePlane := by
    intro x hx
    obtain ⟨j,y,hy,rfl⟩ := mem_iUnion.mp hx
    exact stable_difference (pairSet_plane _ hy) (rationalPoint_plane _)
  have hstep : ∀ x ∈ W,∃ y ∈ W,x=H y := by
    intro x hx
    obtain ⟨j,y,hy,rfl⟩ := mem_iUnion.mp hx
    obtain ⟨a,b,hc,z,hz,hzy⟩ := pair_forward (state (singletonId j)) hy
    have hq := pair_child_carry_mem (state (singletonId j)) a b
      (carryVector_mem (singletonId j).2.1) ⟨z,hz⟩
    have hzs : z ∈ pairSet (state (successor (singletonId j) a b)) := by
      rwa [successor_spec _ _ _ hq]
    have hr := (pair_nonempty_iff_rank_zero _).mp ⟨z,hzs⟩
    obtain ⟨hs,har⟩ := singleton_branches j a b hc hq hr
    let j' := singletonIndex (successor (singletonId j) a b)
    have hj : singletonId j'=successor (singletonId j) a b := singletonIndex_spec hs
    have hzj : z ∈ pairSet (state (singletonId j')) := by rwa [hj]
    have hp : singletonPoint j=digitMap (edgeDigit a) (singletonPoint j') :=
      rationalPoint_step har
    refine ⟨z-singletonPoint j',mem_iUnion.mpr ⟨j',z,hzj,rfl⟩,?_⟩
    rw [← hzy,hp]
    have hsub : H (z-singletonPoint j')=H z-H (singletonPoint j') := by simp [H,M_sub,P_sub]
    rw [hsub]
    unfold digitMap
    abel
  have hzero := compact_H_postfixed_zero hW hWP hstep
  apply Set.Subset.antisymm
  · intro x hx
    have he := hzero (x-singletonPoint k) (mem_iUnion.mpr ⟨k,x,hx,rfl⟩)
    exact mem_singleton_iff.mpr (sub_eq_zero.mp he)
  · exact singleton_subset_iff.mpr (singletonPoint_mem k)

theorem pair_singleton_of_state {s : StateId} (hs : IsSingletonState s) :
    pairSet (state s)={singletonPoint (singletonIndex s)} := by
  have h := pair_singleton (singletonIndex s)
  rwa [singletonIndex_spec hs] at h

end RauzyN4.Coloured.Kernel
