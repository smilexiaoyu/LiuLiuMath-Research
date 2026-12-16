import RauzyN4.RootConnectedSemantics

/-! All-depth connectedness of complete original root carriers. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4
set_option maxHeartbeats 3000000

theorem core_mixed_child (i : Fin 10) (u v : Set R4)
    (hc : coreSet i ⊆ u ∪ v)
    (hu : (coreSet i ∩ u).Nonempty) (hv : (coreSet i ∩ v).Nonempty) :
    ∃ k : Fin 3,(coreChild i k ∩ u).Nonempty ∧ (coreChild i k ∩ v).Nonempty := by
  by_contra hn
  have transport (a b : Fin 3) (hab : (coreChild i a ∩ coreChild i b).Nonempty)
      (ha : (coreChild i a ∩ u).Nonempty) : (coreChild i b ∩ u).Nonempty := by
    obtain ⟨z,hza,hzb⟩ := hab
    rcases hc (coreChild_subset i a hza) with hz|hz
    · exact ⟨z,hzb,hz⟩
    · exact (hn ⟨a,ha,⟨z,hza,hz⟩⟩).elim
  obtain ⟨x,hxi,hxu⟩ := hu
  obtain ⟨y,hyi,hyv⟩ := hv
  rw [coreSet_children i] at hxi hyi
  obtain ⟨a,hxa⟩ := mem_iUnion.mp hxi
  obtain ⟨b,hyb⟩ := mem_iUnion.mp hyi
  have hA : (coreChild i a ∩ u).Nonempty := ⟨x,hxa,hxu⟩
  have h01 : (coreChild i 0 ∩ coreChild i 1).Nonempty := core_children_join i 0
  have h12 : (coreChild i 1 ∩ coreChild i 2).Nonempty := core_children_join i 1
  have h10 : (coreChild i 1 ∩ coreChild i 0).Nonempty := by rwa [inter_comm]
  have h21 : (coreChild i 2 ∩ coreChild i 1).Nonempty := by rwa [inter_comm]
  have hmid : (coreChild i 1 ∩ u).Nonempty := by
    fin_cases a
    · exact transport 0 1 h01 hA
    · exact hA
    · exact transport 2 1 h21 hA
  have hB : (coreChild i b ∩ u).Nonempty := by
    fin_cases b
    · exact transport 1 0 h10 hmid
    · exact hmid
    · exact transport 1 2 h12 hmid
  exact hn ⟨b,hB,⟨y,hyb,hyv⟩⟩

theorem tile_difference_norm {x y : R4} (hx : x ∈ originalTile) (hy : y ∈ originalTile) :
    ‖x-y‖ ≤ 18 := by
  obtain ⟨d,_,rfl⟩ := hx
  obtain ⟨e,_,rfl⟩ := hy
  exact code_difference_norm d e

theorem branch_difference (l : Z4) (x y : R4) :
    branchAffine l x-branchAffine l y=H (x-y) := by
  unfold branchAffine
  have hs : H (x-y)=H x-H y := by simp only [H,M_sub,P_sub]
  rw [hs]
  abel

theorem core_cross_difference (n : ℕ) (i : Fin 10) (u v : Set R4)
    (hc : coreSet i ⊆ u ∪ v)
    (hu : (coreSet i ∩ u).Nonempty) (hv : (coreSet i ∩ v).Nonempty) :
    ∃ x ∈ coreSet i ∩ u,∃ y ∈ coreSet i ∩ v,
      ∃ z ∈ stablePlane,‖z‖ ≤ 18 ∧ x-y=(H^[n]) z := by
  induction n generalizing i u v with
  | zero =>
    obtain ⟨x,hx⟩ := hu
    obtain ⟨y,hy⟩ := hv
    exact ⟨x,hx,y,hy,x-y,stable_difference (pairSet_plane _ hx.1) (pairSet_plane _ hy.1),
      tile_difference_norm (pairSet_subset_tile _ hx.1) (pairSet_subset_tile _ hy.1),rfl⟩
  | succ n ih =>
    obtain ⟨k,hku,hkv⟩ := core_mixed_child i u v hc hu hv
    let j := coreNext i k
    let l := pairLabel (coreEdge i k)
    have him {x : R4} (hx : x ∈ coreSet j) : branchAffine l x ∈ coreSet i :=
      coreChild_subset i k ⟨x,hx,rfl⟩
    have hpre : coreSet j ⊆ branchAffine l ⁻¹' u ∪ branchAffine l ⁻¹' v := by
      intro x hx
      exact hc (him hx)
    have hU : (coreSet j ∩ branchAffine l ⁻¹' u).Nonempty := by
      obtain ⟨x,⟨t,ht,rfl⟩,hu⟩ := hku
      exact ⟨t,ht,hu⟩
    have hV : (coreSet j ∩ branchAffine l ⁻¹' v).Nonempty := by
      obtain ⟨x,⟨t,ht,rfl⟩,hv⟩ := hkv
      exact ⟨t,ht,hv⟩
    obtain ⟨x,hx,y,hy,z,hz,hbound,he⟩ := ih j _ _ hpre hU hV
    refine ⟨branchAffine l x,⟨him hx.1,hx.2⟩,branchAffine l y,⟨him hy.1,hy.2⟩,
      z,hz,hbound,?_⟩
    rw [branch_difference,he,Function.iterate_succ_apply']

theorem core_cross_close (n : ℕ) (i : Fin 10) (u v : Set R4)
    (hc : coreSet i ⊆ u ∪ v)
    (hu : (coreSet i ∩ u).Nonempty) (hv : (coreSet i ∩ v).Nonempty) :
    ∃ x ∈ coreSet i ∩ u,∃ y ∈ coreSet i ∩ v,dist x y ≤ (1/9 : ℝ)^n*18 := by
  obtain ⟨x,hx,y,hy,z,hz,hb,he⟩ := core_cross_difference (16*n) i u v hc hu hv
  refine ⟨x,hx,y,hy,?_⟩
  rw [dist_eq_norm,he]
  exact (H_block_norm n hz).trans (mul_le_mul_of_nonneg_left hb (by positivity))

theorem coreSet_isPreconnected (i : Fin 10) : IsPreconnected (coreSet i) := by
  intro u v hu hv hc hU hV
  let cover : Bool → Set R4 := fun b => if b then u else v
  have hopen : ∀ b,IsOpen (cover b) := by intro b; cases b <;> assumption
  have hcov : coreSet i ⊆ ⋃ b,cover b := by
    intro x hx
    rcases hc hx with h|h
    · exact mem_iUnion.mpr ⟨true,h⟩
    · exact mem_iUnion.mpr ⟨false,h⟩
  obtain ⟨δ,hδ,hballs⟩ := lebesgue_number_lemma_of_metric (pairSet_compact _) hopen hcov
  have hp : Tendsto (fun n : ℕ => (1/9 : ℝ)^n) atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
  have ht : Tendsto (fun n : ℕ => (1/9 : ℝ)^n*18) atTop (𝓝 (0 : ℝ)) := by
    simpa using hp.mul_const 18
  obtain ⟨n,hn⟩ := (ht.eventually (Iio_mem_nhds hδ)).exists
  obtain ⟨x,hx,y,hy,hxy⟩ := core_cross_close n i u v hc hU hV
  obtain ⟨b,hb⟩ := hballs x hx.1
  cases b
  · change Metric.ball x δ ⊆ v at hb
    exact ⟨x,hx.1,hx.2,hb (by simpa using hδ)⟩
  · change Metric.ball x δ ⊆ u at hb
    refine ⟨y,hy.1,hb ?_,hy.2⟩
    rw [Metric.mem_ball,dist_comm]
    exact lt_of_le_of_lt hxy hn

theorem coreSet_isConnected (i : Fin 10) : IsConnected (coreSet i) :=
  ⟨pairSet_nonempty _,coreSet_isPreconnected i⟩

end RauzyN4
