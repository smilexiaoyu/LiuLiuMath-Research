import RauzyN4.CompletionLocalBoundaryCollapse

/-! A finite family of actual half-space normal collapses produces an
open-neighborhood retraction to the literal added boundary, with a controlled
homotopy fixed on every boundary point. No ANR or collar theorem is assumed. -/
noncomputable section
open Set Topology
open scoped ContinuousMap unitInterval
namespace RauzyN4.CompletionBoundaryRetraction
open CompletionGluing CompletionBoundaryCharts CompletionBoundarySurfaceGoal
open CompletionLocalBoundaryCollapse CompletionRetractionGoal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

variable {M : Type} [TopologicalSpace M] {U N : Set M}

def identityPatch : Patch U N where
  region := ∅
  region_open := isOpen_empty
  motion := ContinuousMap.snd
  start := fun _ => rfl
  fixes_boundary := fun _ _ _ => rfl
  fixed_off := fun _ _ _ => rfl
  stays := fun _ _ hx => hx
  collapses := fun _ hx => False.elim hx

def compose (P Q : Patch U N) : Patch U N where
  region := P.region ∪ (fun x => P.motion (1,x)) ⁻¹' Q.region
  region_open := P.region_open.union
    (Q.region_open.preimage (P.motion.continuous.comp (continuous_const.prodMk continuous_id)))
  motion := ⟨fun p => Q.motion (p.1,P.motion p),
    Q.motion.continuous.comp (continuous_fst.prodMk P.motion.continuous)⟩
  start := fun x => by change Q.motion (0,P.motion (0,x)) = x; rw [P.start,Q.start]
  fixes_boundary := fun t x hx => by
    change Q.motion (t,P.motion (t,x)) = x
    rw [P.fixes_boundary t x hx,Q.fixes_boundary t x hx]
  fixed_off := fun t x hx => by
    change Q.motion (t,P.motion (t,x)) = x
    rw [P.fixed_off t x hx,Q.fixed_off t x hx]
  stays := fun t x hx => Q.stays t _ (P.stays t x hx)
  collapses := fun x hx => by
    change Q.motion (1,P.motion (1,x)) ∉ U
    rcases hx with hp | hq
    · rw [Q.fixes_boundary 1 _ (P.collapses x hp)]
      exact P.collapses x hp
    · exact Q.collapses _ hq

def fold (L : List (Patch U N)) : Patch U N :=
  L.foldr compose identityPatch

theorem boundary_in_fold_region (L : List (Patch U N)) (P : Patch U N)
    (hP : P ∈ L) (x : M) (hx : x ∉ U) (hregion : x ∈ P.region) : x ∈ (fold L).region := by
  induction L with
  | nil => simp at hP
  | cons Q rest ih =>
    rcases List.mem_cons.mp hP with he | hr
    · subst P
      exact Or.inl hregion
    · apply Or.inr
      change Q.motion (1,x) ∈ (fold rest).region
      rw [Q.fixes_boundary 1 x hx]
      exact ih hr

theorem whole_boundary_collapse {X : Type} [TopologicalSpace X]
    (c : Completion X) (bc : BoundaryCharts halfInterior c)
    (N : Set c.Carrier) (hN : IsOpen N) (hb : c.coreᶜ ⊆ N) :
    ∃ P : Patch c.core N, c.coreᶜ ⊆ P.region := by
  classical
  have hlocal (z : ↥c.coreᶜ) : ∃ P : Patch c.core N, z.val ∈ P.region :=
    local_collapse_exists c bc N hN z.val z.property (hb z.property)
  choose P hP using hlocal
  have hcover : c.coreᶜ ⊆ ⋃ z : ↥c.coreᶜ, (P z).region := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hP ⟨x,hx⟩⟩
  have hbcompact : IsCompact c.coreᶜ := c.open_embedding.isOpen_range.isClosed_compl.isCompact
  obtain ⟨s,hs⟩ := hbcompact.elim_finite_subcover (fun z : ↥c.coreᶜ => (P z).region)
    (fun z => (P z).region_open) hcover
  let L : List (Patch c.core N) := s.toList.map P
  refine ⟨fold L,?_⟩
  intro x hx
  obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp (hs hx)
  exact boundary_in_fold_region L (P z)
    (List.mem_map.mpr ⟨z,Finset.mem_toList.mpr hz,rfl⟩) x hx hxz

theorem original_frozen_goal : FrozenBoundaryRetractionGoal := by
  intro X _ c bc N hN hb
  obtain ⟨P,hP⟩ := whole_boundary_collapse c bc N hN hb
  let W : Set c.Carrier := N ∩ P.region
  have hbW : c.coreᶜ ⊆ W := fun x hx => ⟨hb hx,hP hx⟩
  let r : C(↥W,ActualBoundary c) :=
    ⟨fun x => ⟨P.motion (1,x.val),P.collapses _ x.property.2⟩,
      (P.motion.continuous.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩
  let H : C(unitInterval × ↥W,↥N) :=
    ⟨fun p => ⟨P.motion (p.1,p.2.val),P.stays p.1 p.2.val p.2.property.1⟩,
      (P.motion.continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  refine ⟨W,hN.inter P.region_open,hbW,inter_subset_left,r,?_,H,?_,?_,?_⟩
  · intro b hb'
    apply Subtype.ext
    exact P.fixes_boundary 1 b.val b.property
  · intro x
    exact P.start x.val
  · intro x
    rfl
  · intro t b hb'
    exact P.fixes_boundary t b.val b.property

end RauzyN4.CompletionBoundaryRetraction
