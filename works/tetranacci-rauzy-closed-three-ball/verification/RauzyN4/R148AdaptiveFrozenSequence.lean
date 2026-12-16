import RauzyN4.R148AdaptiveBlockCoordinates
import RauzyN4.R148LiteralThreeStageConditions

/-! Actual frozen macro stages produced by variable-length, compatible
source corrections. Each compact request is issued at one finite step. -/

noncomputable section
open Set Filter Metric Topology

namespace RauzyN4.R148AdaptiveFrozenSequence

open R148AmbientMacroCover R148AmbientMacroStages R148AdaptiveBlockCoordinates
open R148PhysicalAmbientModelCells R148PhysicalExteriorCells R148PhysicalNormalizedLimits
open R148LiteralPhysicalStageTerminal R148ColourThreeSourceChart BingPhysicalColouredTileTransport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

def Root (S : State) : Prop := S.raw '' sourceSolid = body (S.depth+3) colourThree.val

def Faces (S : State) (ε : ℝ) : Prop :=
  ∀ x ∈ frontier sourceSolid, ∃ s t : ValidAddress, x ∈ S.cell s ∩ S.cell t ∧
    ∀ u ∈ S.cell s ∩ S.cell t, ∀ v ∈ S.cell s ∩ S.cell t, dist u v ≤ ε

def Safe (S : State) (K : Set E3) : Prop :=
  ∀ x ∈ K, ∃ s : ValidAddress, x ∈ S.cell s ∧ S.cell s ⊆ interior sourceSolid

theorem source_compact : IsCompact sourceSolid := by
  rw [← coordinates_image]
  exact (isCompact_closedBall _ _).image coordinates.toHomeomorph.continuous

theorem initial_cell_eq : initialState.cell colourThree = sourceSolid := by
  let f : ℕ → E3 ≃ₜ E3 := fun _ => initialState.stage
  let d : ℕ → ℕ := fun _ => 0
  exact (stage_cell initialState colourThree).symm.trans (initial_cell f d initial_stage rfl)

theorem initial_root : Root initialState := by
  change initialState.raw '' sourceSolid = body (0+3) colourThree.val
  rw [← initial_cell_eq]
  exact initialState.raw.surjective.image_preimage _

theorem initial_faces : Faces initialState (Metric.diam sourceSolid+1) := by
  intro x hx
  have hr : initialState.stage '' sourceSolid = physicalNormalized colourThree.val (0+3) 0 := by
    rw [← initial_cell_eq]
    exact stage_image initialState colourThree
  obtain ⟨t,ht,_⟩ := exterior_of_root_image initialState.stage colourThree sourceSolid 0 hr x hx
  have hB : x ∈ sourceSolid := source_compact.isClosed.closure_eq.subset (frontier_subset_closure hx)
  refine ⟨colourThree,t,⟨initial_cell_eq.symm.subset hB,(stage_cell _ _).subset ht⟩,?_⟩
  intro u hu v hv
  exact (Metric.dist_le_diam_of_mem source_compact.isBounded (initial_cell_eq.subset hu.1)
    (initial_cell_eq.subset hv.1)).trans (by linarith)

def request (k : ℕ) : Set E3 :=
  coordinates.toHomeomorph '' closedBall (0 : V3) (1-(1/2 : ℝ)^(k+1))

theorem request_compact (k : ℕ) : IsCompact (request k) :=
  (isCompact_closedBall _ _).image coordinates.toHomeomorph.continuous

theorem request_interior (k : ℕ) : request k ⊆ interior sourceSolid := by
  rintro _ ⟨u,hu,rfl⟩
  apply coordinates_interior.subset
  refine ⟨u,?_,rfl⟩
  have pos : 0 < (1/2 : ℝ)^(k+1) := by positivity
  exact (mem_closedBall.mp hu).trans_lt (by linarith)

theorem requests_cover {x : E3} (hx : x ∈ interior sourceSolid) : ∃ k, x ∈ request k := by
  obtain ⟨u,hu,rfl⟩ := coordinates_interior.symm.subset hx
  have gap : 0 < 1-dist u 0 := sub_pos.mpr (mem_ball.mp hu)
  have lim : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n,hn⟩ := (lim.eventually (gt_mem_nhds gap)).exists
  refine ⟨n,u,mem_closedBall.mpr ?_,rfl⟩
  rw [pow_succ]
  have pos : 0 ≤ (1/2 : ℝ)^n := by positivity
  change (1/2 : ℝ)^n < 1-dist u 0 at hn
  linarith

def budget : ℕ → ℝ
  | 0 => Metric.diam sourceSolid+1
  | k+1 => (1/2 : ℝ)^(k+1)

theorem budget_tendsto : Tendsto budget atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  cases n with
  | zero => omega
  | succ k => rfl

/-- The one finite geometric operation consumed by the scheduler. It is
proved from the separate stopped-cell and planar input in the block module. -/
def FiniteOperation (g : Ambient) : Prop :=
  ∀ (S : State), Root S → ∀ k : ℕ, ∃ b : Step S,
    Faces (next g S b) (budget (k+1)) ∧ Safe (next g S b) (request k)

private def move {g : Ambient} (op : FiniteOperation g) (k : ℕ) (p : {S : State // Root S}) : Step p.val :=
  Classical.choose (op p.val p.property k)

private noncomputable def cycle {g : Ambient} (hg : Advances g) (op : FiniteOperation g) : ℕ → {S : State // Root S}
  | 0 => ⟨initialState,initial_root⟩
  | k+1 =>
    let p := cycle hg op k
    let b := move op k p
    ⟨next g p.val b,advance_raw_image hg p.val b colourThree p.val.depth p.property⟩

/-- The products of all chosen edits and all raw macro extensions give
the ambient homeomorphisms themselves, with their exact old-set images. -/
theorem exists_sequence {g : Ambient} (hg : Advances g) (op : FiniteOperation g) :
    ∃ (f : ℕ → E3 ≃ₜ E3) (depth : ℕ → ℕ),
    (∀ x, f 0 x = x) ∧ depth 0 = 0 ∧ StrictMono depth ∧ Tendsto depth atTop atTop ∧
    (∀ a (s : ValidAddress) n, a ≤ n → f n '' modelCell f depth a s =
      physicalNormalized s.val (depth n-depth a+3) (depth a)) ∧
    (∀ a x, x ∈ frontier sourceSolid → ∃ s t : ValidAddress,
      x ∈ modelCell f depth a s ∩ modelCell f depth a t ∧
      ∀ u ∈ modelCell f depth a s ∩ modelCell f depth a t,
      ∀ v ∈ modelCell f depth a s ∩ modelCell f depth a t, dist u v ≤ budget a) ∧
    (∀ x ∈ interior sourceSolid, ∃ (a : ℕ) (s : ValidAddress),
      x ∈ modelCell f depth a s ∧ modelCell f depth a s ⊆ interior sourceSolid) := by
  let T (a : ℕ) := (cycle hg op a).val
  let b (a : ℕ) := move op a (cycle hg op a)
  let depth (a : ℕ) := (T a).depth
  let f (a : ℕ) := (T a).stage
  have step (a : ℕ) : T (a+1) = next g (T a) (b a) := rfl
  have jump (a : ℕ) : depth (a+1) = depth a + (b a).length := rfl
  have mono : StrictMono depth := strictMono_nat_of_lt_succ (fun a => by
    rw [jump]
    have hp := (b a).positive
    omega)
  have unbounded (n : ℕ) : n ≤ depth n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact (Nat.succ_le_succ ih).trans (mono (Nat.lt_succ_self n))
  have cofinal : Tendsto depth atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro n
    exact (eventually_ge_atTop n).mono (fun k hk => hk.trans (unbounded k))
  have cell (a : ℕ) (s : ValidAddress) : modelCell f depth a s = (T a).cell s := stage_cell _ _
  have whole (a : ℕ) (s : ValidAddress) (n : ℕ) (han : a ≤ n) :
      (T n).raw '' (T a).cell s = body (depth n-depth a+3) s.val := by
    induction n, han using Nat.le_induction with
    | base => simpa only [R148AdaptiveBlockCoordinates.State.cell, Nat.sub_self, Nat.zero_add] using
        ((T a).raw.surjective.image_preimage (body 3 s.val))
    | succ n hn ih =>
      rw [step]
      have im := advance_raw_image hg (T n) (b n) s (depth n-depth a) ih
      have d := mono.monotone hn
      rw [jump]
      convert im using 2 <;> omega
  have coherent (a : ℕ) (s : ValidAddress) (n : ℕ) (han : a ≤ n) :
      f n '' modelCell f depth a s = physicalNormalized s.val (depth n-depth a+3) (depth a) := by
    rw [cell]
    calc
      _ = planeChart (depth n+3) '' ((T n).raw '' (T a).cell s) := (Set.image_image _ _ _).symm
      _ = _ := by
        rw [whole a s n han]
        have d := mono.monotone han
        rw [show depth n+3=depth a+(depth n-depth a+3) by omega,image_body]
  have chosen (a : ℕ) : Faces (T (a+1)) (budget (a+1)) ∧ Safe (T (a+1)) (request a) :=
    Classical.choose_spec (op (T a) (cycle hg op a).property a)
  refine ⟨f,depth,initial_stage,rfl,mono,cofinal,coherent,?_,?_⟩
  · intro a
    simp only [cell]
    cases a with
    | zero => exact initial_faces
    | succ a => exact (chosen a).1
  · intro x hx
    obtain ⟨a,ha⟩ := requests_cover hx
    obtain ⟨s,hs,hsub⟩ := (chosen a).2 x ha
    exact ⟨a+1,s,(cell _ _).symm.subset hs,(cell _ _).subset.trans hsub⟩

end RauzyN4.R148AdaptiveFrozenSequence
