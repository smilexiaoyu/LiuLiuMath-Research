import RauzyN4.ExclusivePropagation

/-! Root-exclusive points occur in EVERY exact small descendant, hence are
dense in each complete original root. No zero-measure exceptions are removed. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4
set_option maxHeartbeats 3000000

def coreExclusive (i : Fin 10) : Set R4 := {x | x ∈ coreSet i ∧ NoThird (pairVector (corePair i)) x}

theorem coreWordSet_has_exclusive (n : ℕ) (i : Fin 10) (w : Fin n → Fin 3) :
    ∃ x ∈ coreWordSet n i w,NoThird (pairVector (corePair i)) x := by
  induction n generalizing i with
  | zero => exact core_exclusive_nonempty i
  | succ n ih =>
    obtain ⟨x,hx,hN⟩ := ih (coreNext i (w 0)) (fun j => w j.succ)
    refine ⟨branchAffine (pairLabel (coreEdge i (w 0))) x,⟨x,hx,rfl⟩,?_⟩
    exact coreBranch_preserves_noThird i (w 0) (coreWordSet_subset n _ _ hx) hN

theorem coreExclusive_dense (i : Fin 10) : closure (coreExclusive i)=coreSet i := by
  apply Set.Subset.antisymm
  · exact (pairSet_compact (corePair i)).isClosed.closure_subset_iff.mpr (fun _ h => h.1)
  · intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hp : Tendsto (fun n : ℕ => (1/9 : ℝ)^n*18) atTop (𝓝 (0 : ℝ)) := by
      have h := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num : |(1/9 : ℝ)|<1)
      simpa using h.mul_const 18
    obtain ⟨n,hn⟩ := (hp.eventually (Iio_mem_nhds hε)).exists
    obtain ⟨w,hw⟩ := coreWordSet_cover (16*n) i hx
    obtain ⟨y,hy,hN⟩ := coreWordSet_has_exclusive (16*n) i w
    exact ⟨y,⟨coreWordSet_subset _ _ _ hy,hN⟩,
      lt_of_le_of_lt (coreWordSet_diameter n i w hw hy) hn⟩

def rootExclusive (r : Fin 12) : Set R4 := {x | x ∈ rootContact r ∧ NoThird (rootAt r) x}

theorem rootCoreTransport_noThird (r : Fin 12) {x : R4}
    (hx : NoThird (pairVector (corePair (rootCoreIndex r))) x) :
    NoThird (rootAt r) (rootCoreTransport r x) := by
  rw [rootCore_vector] at hx
  cases h : rootCoreReverse r
  · simp only [h,Bool.false_eq_true,ite_false] at hx
    simpa only [rootCoreTransport,h,Bool.false_eq_true,ite_false,Homeomorph.refl_apply,id_eq] using hx
  · simp only [h,ite_true] at hx
    have hn := noThird_neg hx
    rw [neg_neg,proj_neg,sub_neg_eq_add] at hn
    simp only [rootCoreTransport,h,ite_true]
    change NoThird (rootAt r) (proj (rootAt r)+x)
    simpa only [add_comm] using hn

theorem rootExclusive_dense (r : Fin 12) : closure (rootExclusive r)=rootContact r := by
  apply Set.Subset.antisymm
  · exact (rootContact_isCompact r).isClosed.closure_subset_iff.mpr (fun _ h => h.1)
  · have hs : rootCoreTransport r '' coreExclusive (rootCoreIndex r) ⊆ rootExclusive r := by
      rintro x ⟨y,hy,rfl⟩
      refine ⟨?_,rootCoreTransport_noThird r hy.2⟩
      rw [rootContact,← rootCoreTransport_image]
      exact ⟨y,hy.1,rfl⟩
    have hc := closure_mono hs
    rw [← (rootCoreTransport r).image_closure,coreExclusive_dense,rootCoreTransport_image] at hc
    exact hc

theorem root_noThird_avoids_lattice {r : Fin 12} {x : R4} (hx : x ∈ rootExclusive r)
    {q : Z4} (hq : IsA3 q) (hq0 : q ≠ 0) (hqr : q ≠ rootAt r) : x ∉ translatedTile q := by
  intro hxq
  have ha := (eighteen_a3_ne_zero (twelveRoots_subset_eighteen (rootAt_mem r))).1
  have hN : q ∈ eighteenShifts := (complete_neighbor_classification q).mp ⟨hq,hq0,⟨_,hx.1.1,hxq⟩⟩
  have hd : Contact (q-rootAt r) := by
    refine ⟨x-latticeVec (rootAt r),hx.1.2,x-latticeVec q,hxq,?_⟩
    rw [latticeVec_sub]
    abel
  have hD := neighbor_mem_eighteen ⟨IsA3_sub hq ha,sub_ne_zero.mpr hqr,hd⟩
  apply hx.2 q (eighteen_subset_carries hN) (eighteen_subset_carries hD)
  rwa [shiftedSet_of_A3 hq]

end RauzyN4
