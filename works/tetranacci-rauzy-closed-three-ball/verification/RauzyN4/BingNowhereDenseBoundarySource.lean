import RauzyN4.BingForwardMarkedIteration

/-! Every basic source neighbourhood acquires a permanent point over the actual
complement. The limiting preimage of the fixed-word frontier is nowhere dense. -/
noncomputable section
open Set Metric Filter Topology
namespace RauzyN4.BingNowhereDenseBoundarySource
open BingOriginalDenseMarks BingActualFixedWordThreeColor
open BingCompatibleBoundaryRefinement BingForwardMarkedIteration
open R148ActualEuclideanBoundarySphere
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

private theorem source_basis : ∃ U : ℕ → Set E,
    TopologicalSpace.IsTopologicalBasis (range U) ∧ ∀ n, (U n).Nonempty := by
  obtain ⟨T, hc, hne, hb⟩ := TopologicalSpace.exists_countable_basis E
  obtain ⟨V, hV, _, _⟩ := hb.exists_nonempty_subset Set.univ_nonempty isOpen_univ
  obtain ⟨U, heq⟩ := hc.exists_eq_range ⟨V,hV⟩
  subst T
  refine ⟨U, hb, fun n => Set.nonempty_iff_ne_empty.mpr ?_⟩
  intro h
  apply hne
  exact ⟨n, h⟩

private theorem dense_boundary_complement : Dense fixedWordBoundaryᶜ := by
  apply interior_eq_empty_iff_dense_compl.mp
  rw [fixedWordBoundary_eq_embedding_range, boundaryEmbedding_range_eq_frontier]
  exact interior_frontier euclideanTile_isClosed

private structure Stage (N : ℕ → ℕ) (n : ℕ) where
  H : E ≃ₜ E
  guard : Finset E
  markOn : ∀ i < N n, (mark i : E) ∈ H '' A
  off : ∀ y ∈ guard, y ∉ fixedWordBoundary

private structure Next {N : ℕ → ℕ} {n : ℕ} (c : ℝ) (U : Set E)
    (s : Stage N n) (t : Stage N (n+1)) : Prop where
  mark : ∀ i < N n, t.H (s.H.symm (BingOriginalDenseMarks.mark i : E)) =
    (BingOriginalDenseMarks.mark i : E)
  cost : ∀ x, dist (s.H x) (t.H x) ≤ c
  outside : ∀ y, y ∉ thickening (c/3) fixedWordBoundary → t.H.symm y = s.H.symm y
  grows : s.guard ⊆ t.guard
  guards : ∀ y ∈ t.guard, t.H.symm y = s.H.symm y
  sample : ∃ y ∈ t.guard, s.H.symm y ∈ U

/-- The same sequence has the summable forward bound, permanent dense boundary
marks, exact inverse stabilization off shrinking boundary tubes, and dense
preimage of the complement. -/
theorem exists_guarded_forward_limit_from_seed (b : ℕ → ℝ)
    (hb : ∀ n, 0 < b n) (hs : Summable b) :
    ∃ N₀ : ℕ, ∀ H₀ : E ≃ₜ E, (∀ i < N₀, (mark i : E) ∈ H₀ '' A) →
      ∃ (H : ℕ → E ≃ₜ E) (f : E → E) (source : ℕ → ↥A),
        H 0 = H₀ ∧ ForwardMarkedLimit b H f source ∧ Dense (f ⁻¹' fixedWordBoundaryᶜ) := by
  classical
  obtain ⟨U, hU, hUne⟩ := source_basis
  choose δ hδ refinePrefix using fun n =>
    exists_guarded_refinement_radius (div_pos (hb n) (by norm_num : 0 < (3 : ℝ)))
  obtain ⟨N, hN, hnet⟩ := exists_strictMono_prefix_nets δ hδ
  refine ⟨N 0, ?_⟩
  intro H₀ hseed
  let initial : Stage N 0 := ⟨H₀, ∅, hseed, by simp⟩
  have advance (n : ℕ) (s : Stage N n) : ∃ t : Stage N (n+1), Next (b n) (U n) s t := by
    obtain ⟨y, hy, z, hz, hzy⟩ := dense_boundary_complement.exists_mem_open
      (s.H.isOpenMap _ (hU.isOpen (mem_range_self n))) ((hUne n).image s.H)
    let Q := insert y s.guard
    have hQ (a : E) (ha : a ∈ Q) : a ∉ fixedWordBoundary := by
      rcases Finset.mem_insert.mp ha with rfl | h
      · exact hy
      · exact s.off _ h
    obtain ⟨k,hfix,him,hcost,_,hout,hkeep⟩ :=
      refinePrefix n s.H (N n) (N (n+1)) Q hQ s.markOn (hnet n)
    refine ⟨⟨s.H.trans k, Q, him, hQ⟩, ?_, ?_, ?_, Finset.subset_insert _ _, ?_, ?_⟩
    · intro i hi
      simpa only [Homeomorph.trans_apply, Homeomorph.apply_symm_apply] using hfix i hi
    · intro x
      change dist (s.H x) (k (s.H x)) ≤ b n
      rw [dist_comm]
      exact (hcost _).trans (by linarith)
    · intro v hv
      have hkv : k v = v := hout hv
      exact congrArg s.H.symm (k.injective ((k.apply_symm_apply v).trans hkv.symm))
    · intro v hv
      have hkv := hkeep v hv
      exact congrArg s.H.symm (k.injective ((k.apply_symm_apply v).trans hkv.symm))
    · exact ⟨y, Finset.mem_insert_self _ _, by rwa [← hzy, s.H.symm_apply_apply]⟩
  let d : (n : ℕ) → Stage N n := Nat.rec (motive := Stage N) initial
    (fun n s => (advance n s).choose)
  let H (n : ℕ) := (d n).H
  have step (n : ℕ) : Next (b n) (U n) (d n) (d (n+1)) := (advance n (d n)).choose_spec
  have hfor (n : ℕ) (x : E) : dist (H n x) (H (n+1) x) ≤ b n := (step n).cost x
  have hij (i n : ℕ) (hi : i < N n) :
      (H (n+1)).symm (mark i : E) = (H n).symm (mark i : E) :=
    (H (n+1)).injective (((H (n+1)).apply_symm_apply _).trans ((step n).mark i hi).symm)
  have hiN (i : ℕ) : i < N (i+1) := (Nat.lt_succ_self i).trans_le (hN.id_le _)
  let x (i : ℕ) : E := (H (i+1)).symm (mark i : E)
  have hxA (i : ℕ) : x i ∈ A := by
    obtain ⟨z,hz,h⟩ := (d (i+1)).markOn i (hiN i)
    change (H (i+1)).symm (mark i : E) ∈ A
    change H (i+1) z = (mark i : E) at h
    rwa [← h, Homeomorph.symm_apply_apply]
  let source (i : ℕ) : ↥A := ⟨x i,hxA i⟩
  have hiInv (i n : ℕ) (hn : i+1 ≤ n) : (H n).symm (mark i : E) = x i := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (hij i n (lt_of_lt_of_le (hiN i) (hN.monotone hn))).trans ih
  have hiFor (i n : ℕ) (hn : i < n) : H n (source i : E) = (mark i : E) := by
    change H n (x i) = (mark i : E)
    rw [← hiInv i n hn, Homeomorph.apply_symm_apply]
  obtain ⟨f, hlim, htail⟩ := BingAmbientLimit.exists_uniformLimit_of_summable_dist
    (fun n => (H n : E → E)) b hs hfor
  have hfc : Continuous f := hlim.continuous (Eventually.of_forall (fun n => (H n).continuous)).frequently
  have hfmark (i : ℕ) : f (source i : E) = (mark i : E) := by
    have heq := (eventually_gt_atTop i).mono (fun n hn => (hiFor i n hn).symm)
    exact tendsto_nhds_unique (hlim.tendsto_at (source i : E)) (tendsto_const_nhds.congr' heq)
  have hsinj : Function.Injective source := by
    intro i j h
    exact coe_mark_injective ((hfmark i).symm.trans
      ((congrArg (fun u : ↥A => f (u : E)) h).trans (hfmark j)))
  refine ⟨H,f,source, rfl, ⟨hfor, fun n => (step n).outside, hlim, htail, hfc,
    hsinj, hiFor, hiInv, hfmark, ?_⟩, ?_⟩
  · rw [fixedWordBoundary_eq_closure_range_mark]
    apply closure_minimal _ ((isCompact_sphere (0 : E) 1).image hfc).isClosed
    rintro _ ⟨i,rfl⟩
    exact ⟨(source i : E), (source i).property, hfmark i⟩
  · apply dense_iff_inter_open.mpr
    intro V ho hne
    obtain ⟨_, ⟨n,rfl⟩, _, hsub⟩ := hU.exists_nonempty_subset hne ho
    obtain ⟨y, hy, hyU⟩ := (step n).sample
    let w := (H n).symm y
    have hsamp (m : ℕ) (hm : n+1 ≤ m) : y ∈ (d m).guard ∧ (H m).symm y = w := by
      induction m, hm using Nat.le_induction with
      | base => exact ⟨hy, (step n).guards y hy⟩
      | succ m hm ih =>
        have hnext := (step m).grows ih.1
        exact ⟨hnext, ((step m).guards y hnext).trans ih.2⟩
    have heq : (fun _ : ℕ => y) =ᶠ[atTop] (fun m => H m w) := by
      filter_upwards [eventually_ge_atTop (n+1)] with m hm
      rw [← (hsamp m hm).2, Homeomorph.apply_symm_apply]
    have hfw : f w = y := tendsto_nhds_unique (hlim.tendsto_at w) (tendsto_const_nhds.congr' heq)
    exact ⟨w, hsub hyU, by change f w ∉ fixedWordBoundary; rw [hfw]; exact (d (n+1)).off _ hy⟩

theorem exists_nowhere_dense_boundary_source (b : ℕ → ℝ)
    (hb : ∀ n, 0 < b n) (hs : Summable b) :
    ∃ (H : ℕ → E ≃ₜ E) (f : E → E) (source : ℕ → ↥A),
      ForwardMarkedLimit b H f source ∧ Dense (f ⁻¹' fixedWordBoundaryᶜ) := by
  obtain ⟨N, run⟩ := exists_guarded_forward_limit_from_seed b hb hs
  obtain ⟨_,G,_,_,_,_,hG,_,_⟩ := BingExactDenseInterpolation.exists_fixed_word_exact_dense_interpolation
  obtain ⟨H, f, s, _, data, dense⟩ := run (G N) (fun i hi =>
    ⟨sphereParameter i, (sphereParameter i).property, hG N i hi⟩)
  exact ⟨H, f, s, data, dense⟩

end RauzyN4.BingNowhereDenseBoundarySource
