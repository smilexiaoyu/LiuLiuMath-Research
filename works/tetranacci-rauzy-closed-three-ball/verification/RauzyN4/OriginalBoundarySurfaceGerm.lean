import RauzyN4.FrozenOriginalSurfaceGermGoal

/-! Completion boundary components give a CANONICAL surface label to each
original side germ. The label is fixed before arbitrary neighborhood refinements.
The proof uses actual compact boundary sets and original M0; no collar is assumed. -/
noncomputable section
open Set Topology
namespace RauzyN4.OriginalBoundarySurfaceGerm
open CompletionGluing CompletionBoundaryCharts CompletionBoundarySurfaceGoal
open CompletionBoundaryDecompositionGoal ActualCompletionBoundaryComponents
open ActualCompletionBoundarySurface FiniteBoundarySeparation
open GlobalPairEmbedding GlobalSafeRemainder GlobalLocalCapture OriginalEndUniqueness
open OriginalSurfaceGermGoal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000

/-- Shrink actual separated boundary neighborhoods so their CLOSURES have
exactly the same surface traces. This is what makes the germ label intrinsic. -/
theorem closed_trace_neighborhoods {X : Type} [TopologicalSpace X]
    (c : Completion X) (bc : BoundaryCharts halfInterior c) :
    ∃ V : ComponentIndex c → Set c.Carrier,
      (∀ i, IsOpen (V i) ∧ componentImage c i ⊆ V i ∧
        closure (V i) ∩ c.coreᶜ = componentImage c i) ∧
      Pairwise (fun i j => Disjoint (V i) (V j)) ∧ c.coreᶜ ⊆ ⋃ i,V i := by
  classical
  obtain ⟨W,hW,hd,hb⟩ := actual_boundary_neighborhoods c bc univ isOpen_univ (subset_univ _)
  have hFW (i : ComponentIndex c) : componentImage c i ⊆ W i := by
    rw [← (hW i).2.2]
    exact inter_subset_left
  have hsmall (i : ComponentIndex c) : ∃ V : Set c.Carrier,
      IsOpen V ∧ componentImage c i ⊆ V ∧ closure V ⊆ W i :=
    (componentImage_compact c bc i).exists_isOpen_closure_subset
      ((hW i).1.mem_nhdsSet.mpr (hFW i))
  choose V hV hFV hcl using hsmall
  have hVW (i : ComponentIndex c) : V i ⊆ W i := subset_closure.trans (hcl i)
  refine ⟨V,?_,fun i j hij => (hd hij).mono (hVW i) (hVW j),?_⟩
  · intro i
    refine ⟨hV i,hFV i,?_⟩
    apply Subset.antisymm
    · intro z hz
      exact (hW i).2.2.subset ⟨hcl i hz.1,hz.2⟩
    · intro z hz
      refine ⟨subset_closure (hFV i hz),?_⟩
      rw [← componentImages_cover c]
      exact mem_iUnion.mpr ⟨i,hz⟩
  · rw [← componentImages_cover c]
    exact iUnion_mono hFV

/-- Compactness upgrades capture by ONE closed-trace neighborhood to capture
by EVERY neighborhood of its actual boundary surface. -/
theorem surface_germ_of_captured_trace
    (U : Set stablePlane) (p : stablePlane) (hp : p ∉ U)
    (c : Completion ↥U) (i : ComponentIndex c) (V : Set c.Carrier)
    (htrace : closure V ∩ c.coreᶜ = componentImage c i)
    (hcap : CapturesAt U p c V) : SurfaceGerm U p c i := by
  intro N hN hFN
  let W : Set c.Carrier := N ∪ (closure V)ᶜ
  have hW : IsOpen W := hN.union isClosed_closure.isOpen_compl
  have hb : c.coreᶜ ⊆ W := by
    intro z hz
    by_cases hv : z ∈ closure V
    · exact Or.inl (hFN (htrace.subset ⟨hv,hz⟩))
    · exact Or.inr hv
  obtain ⟨eta,heta,hescape⟩ := CompletionEndCapture.boundary_escape U p hp c W hW hb
  obtain ⟨delta,hd,hnear⟩ := hcap
  refine ⟨min eta delta,lt_min heta hd,?_⟩
  intro x hx
  have hu := hescape x (Metric.ball_subset_ball (min_le_left eta delta) hx)
  have hv := hnear x (Metric.ball_subset_ball (min_le_right eta delta) hx)
  exact hu.resolve_right (fun hn => hn (subset_closure hv))

/-- One actual compact connected boundary 2-manifold serves the whole germ,
not a new label selected separately for each loop or target neighborhood. -/
theorem original_frozen_goal : FrozenOriginalSurfaceGermGoal := by
  intro central hc inside p hp U hU r hr hcatch c bc
  obtain ⟨V,hV,hd,hcover⟩ := closed_trace_neighborhoods c bc
  obtain ⟨i,hi,hunique⟩ := original_unique_end central hc inside p hp
    U hU r hr hcatch c (ComponentIndex c) V (fun i => (hV i).1) hd hcover
  have hpU : p ∉ U := fun h =>
    OriginalCompletionEndCapture.frontier_not_side central inside p hp (hU h)
  refine ⟨i,surface_germ_of_captured_trace U p hpU c i (V i) (hV i).2.2 hi,?_⟩
  intro j hj
  exact hunique j (hj (V j) (hV j).1 (hV j).2.1)

end RauzyN4.OriginalBoundarySurfaceGerm
