import RauzyN4.CompletionLocalInwardPush

/-! Finite composition keeps a crucial geometric invariant: a point that
has not yet entered the interior has not moved. Thus one finite original
boundary cover suffices at every strictly positive common time. -/
noncomputable section
open Set Topology
open scoped ContinuousMap unitInterval
namespace RauzyN4.CompletionInwardComposition
open CompletionGluing CompletionBoundaryCharts CompletionLocalInwardPush
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

variable {M : Type} [TopologicalSpace M] {U N : Set M}

def identityPush : Push U N where
  region := ∅
  region_open := isOpen_empty
  motion := ContinuousMap.snd
  start := fun _ => rfl
  preserves := fun _ _ hx => hx
  fixed_off := fun _ _ _ => rfl
  stays := fun _ _ hx => hx
  interior_or_fixed := fun _ _ => Or.inr rfl
  pushes_region := fun _ _ _ hx => False.elim hx

def compose (P Q : Push U N) : Push U N where
  region := P.region ∪ Q.region
  region_open := P.region_open.union Q.region_open
  motion := ⟨fun p => Q.motion (p.1,P.motion p),
    Q.motion.continuous.comp (continuous_fst.prodMk P.motion.continuous)⟩
  start := fun x => by change Q.motion (0,P.motion (0,x)) = x; rw [P.start,Q.start]
  preserves := fun t x hx => Q.preserves t _ (P.preserves t x hx)
  fixed_off := fun t x hx => by
    change Q.motion (t,P.motion (t,x)) = x
    rw [P.fixed_off t x hx,Q.fixed_off t x hx]
  stays := fun t x hx => Q.stays t _ (P.stays t x hx)
  interior_or_fixed := fun t x => by
    rcases P.interior_or_fixed t x with hp | hp
    · exact Or.inl (Q.preserves t _ hp)
    · change Q.motion (t,P.motion (t,x)) ∈ U ∨ Q.motion (t,P.motion (t,x)) = x
      rw [hp]
      exact Q.interior_or_fixed t x
  pushes_region := fun t x ht hx => by
    rcases hx with hp | hq
    · exact Q.preserves t _ (P.pushes_region t x ht hp)
    · rcases P.interior_or_fixed t x with hp | hp
      · exact Q.preserves t _ hp
      · change Q.motion (t,P.motion (t,x)) ∈ U
        rw [hp]
        exact Q.pushes_region t x ht hq

def fold (L : List (Push U N)) : Push U N :=
  L.foldr compose identityPush

theorem region_of_mem (L : List (Push U N)) (P : Push U N) (hP : P ∈ L) :
    P.region ⊆ (fold L).region := by
  induction L with
  | nil => simp at hP
  | cons Q rest ih =>
    rcases List.mem_cons.mp hP with he | hr
    · subst P
      exact subset_union_left
    · exact (ih hr).trans subset_union_right

/-- Actual global inward homotopy. A finite cover is selected from the
original chart-produced pushes, not supplied as a certificate. -/
theorem original_frozen_goal : CompletionInwardGoal.FrozenRelativeInwardHomotopyGoal := by
  classical
  intro X _ c bc N hN hboundary
  have hlocal (z : ↥c.coreᶜ) : ∃ P : Push c.core N, z.val ∈ P.region :=
    local_push_exists c bc N hN z.val z.property (hboundary z.property)
  choose P hP using hlocal
  have hcover : c.coreᶜ ⊆ ⋃ z : ↥c.coreᶜ, (P z).region := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hP ⟨x,hx⟩⟩
  have hbcompact : IsCompact c.coreᶜ := c.open_embedding.isOpen_range.isClosed_compl.isCompact
  obtain ⟨s,hs⟩ := hbcompact.elim_finite_subcover (fun z : ↥c.coreᶜ => (P z).region)
    (fun z => (P z).region_open) hcover
  let L : List (Push c.core N) := s.toList.map P
  let F := fold L
  have hregion : c.coreᶜ ⊆ F.region := by
    intro x hx
    obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp (hs hx)
    exact region_of_mem L (P z) (List.mem_map.mpr ⟨z,Finset.mem_toList.mpr hz,rfl⟩) hxz
  refine ⟨F.motion,F.start,?_,F.preserves,F.fixed_off,F.stays⟩
  intro t x ht
  by_cases hx : x ∈ c.core
  · exact F.preserves t x hx
  · exact F.pushes_region t x ht (hregion hx)

end RauzyN4.CompletionInwardComposition
