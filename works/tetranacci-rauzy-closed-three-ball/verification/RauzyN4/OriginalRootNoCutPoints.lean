import RauzyN4.OriginalRecursiveCircleSkeleton
import RauzyN4.RootLocalPaths

/-! No cut points in the ORIGINAL complete core carriers and twelve roots.
Connectedness is proved from dense actual punctured circles at every scale,
not from ANR, global contractibility, or ambient complement nonseparation. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.Noncut
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def allCircleSkeleton (i : Fin 10) : Set R4 := ⋃ n : ℕ, circleSkeleton n i

theorem allSkeleton_subset_core (i : Fin 10) : allCircleSkeleton i ⊆ coreSet i :=
  iUnion_subset (fun n => skeleton_subset_core n i)

theorem allSkeleton_puncture_connected (i : Fin 10) (p : R4) :
    IsConnected (allCircleSkeleton i \ {p}) := by
  obtain ⟨z,hz,hzp⟩ := (coreCircle_puncture i p).nonempty
  have he : allCircleSkeleton i \ {p} = ⋃ n : ℕ, circleSkeleton n i \ {p} := by
    ext x; simp only [allCircleSkeleton,Set.mem_sdiff,mem_iUnion]; aesop
  rw [he]
  refine ⟨⟨z,mem_iUnion_of_mem 0 ⟨hz,hzp⟩⟩, ?_⟩
  apply isPreconnected_iUnion
    (s := fun n : ℕ => circleSkeleton n i \ {p})
    ⟨z,mem_iInter.mpr (fun n => ⟨coreCircle_subset_skeleton n i hz,hzp⟩)⟩
  intro n
  exact ((skeleton_connected_and_punctured n i).2 p).isPreconnected

/-- Every complete carrier point is approximated by points on actual
recursive circles avoiding any prescribed point p. -/
theorem core_subset_closure_punctured_skeleton (i : Fin 10) (p : R4) :
    coreSet i ⊆ closure (allCircleSkeleton i \ {p}) := by
  intro x hx
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hp : Tendsto (fun n : ℕ => (1/9 : ℝ)^n*18) atTop (𝓝 (0 : ℝ)) := by
    have h := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num : |(1/9 : ℝ)| < 1)
    simpa using h.mul_const 18
  obtain ⟨n,hn⟩ := (hp.eventually (Iio_mem_nhds hε)).exists
  obtain ⟨w,hw⟩ := coreWordSet_cover (16*n) i hx
  obtain ⟨y,hy,hyp⟩ := ((leaf_connected_and_punctured (16*n) i w).2 p).nonempty
  refine ⟨y,⟨mem_iUnion_of_mem (16*n) (leaf_subset_skeleton _ _ _ hy),hyp⟩,?_⟩
  exact lt_of_le_of_lt (coreWordSet_diameter n i w hw (leaf_subset_word _ _ _ hy)) hn

/-- Every point deletion from every complete original core remains connected. -/
theorem core_puncture_connected (i : Fin 10) (p : R4) :
    IsConnected (coreSet i \ {p}) :=
  (allSkeleton_puncture_connected i p).subset_closure
    (fun _ hx => ⟨allSkeleton_subset_core i hx.1,hx.2⟩)
    (fun _ hx => core_subset_closure_punctured_skeleton i p hx.1)

/-- All twelve unchanged ORIGINAL root contacts have no cut points. -/
theorem original_roots_no_cut_points (r : Fin 12) (p : R4) :
    IsConnected (rootContact r \ {p}) := by
  rw [rootContact, ← rootCoreTransport_image r]
  exact image_puncture_connected (coreSet_isConnected _) (core_puncture_connected _)
    (rootCoreTransport r).continuous (rootCoreTransport r).injective.injOn p

end RauzyN4.Noncut
