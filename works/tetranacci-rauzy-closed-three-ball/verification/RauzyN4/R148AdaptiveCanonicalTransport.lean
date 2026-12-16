import RauzyN4.R148AdaptiveProtectedBlock
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Actual variable blocks are conjugates of blocks in the unchanged
canonical raw tiling. Ordinary identifications from earlier cap moves
do not enter the PL reader or change its literal labels. -/

noncomputable section
open Set Metric Filter Topology

namespace RauzyN4.R148AdaptiveCanonicalTransport

open R148AmbientMacroCover R148AmbientMacroStages R148AdaptiveBlockCoordinates
open R148AdaptiveFrozenSequence R148AdaptiveRootPartition R148AdaptiveFiniteGeometry
open R148AdaptiveProtectedBlock R148PhysicalAmbientModelCells R148PhysicalNormalizedLimits
open R148PhysicalExteriorCells R148ColourThreeSourceChart R148LiteralPhysicalStageTerminal
open R148LiteralThreeStageConditions BingPhysicalColouredTileTransport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

def canonical (g : Ambient) (d : ℕ) : State := ⟨d,initialState.raw.trans (power g d)⟩

theorem canonical_root {g : Ambient} (hg : Advances g) (d : ℕ) : Root (canonical g d) := by
  calc
    (canonical g d).raw '' sourceSolid = power g d '' (initialState.raw '' sourceSolid) := by
      change (fun x : E3 => power g d (initialState.raw x)) '' sourceSolid =
        power g d '' (initialState.raw '' sourceSolid)
      exact (Set.image_image (power g d) initialState.raw sourceSolid).symm
    _ = power g d '' body (0+3) colourThree.val := congrArg (fun A : Set stablePlane => power g d '' A) initial_root
    _ = _ := by
      change power g d '' body (0+3) colourThree.val = body (d+3) colourThree.val
      simpa only [Nat.zero_add] using power_bodies hg colourThree 0 d

def changeChart (P S : State) : E3 ≃ₜ E3 := P.raw.trans S.raw.symm

private theorem chart_value (P S : State) (x : E3) :
    S.raw (changeChart P S x) = P.raw x := S.raw.apply_symm_apply _

private theorem chart_image (P S : State) (A : Set stablePlane) :
    changeChart P S '' (P.raw ⁻¹' A) = S.raw ⁻¹' A := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    change S.raw (changeChart P S x) ∈ A
    rw [chart_value]
    exact hx
  · intro hy
    exact ⟨P.raw.symm (S.raw y),by change P.raw (P.raw.symm (S.raw y)) ∈ A; rwa [P.raw.apply_symm_apply],
      by change S.raw.symm (P.raw (P.raw.symm (S.raw y))) = y; rw [P.raw.apply_symm_apply,S.raw.symm_apply_apply]⟩

private theorem rebase_root (P S : State) (same : P.depth = S.depth) (pR : Root P) (sR : Root S) :
    changeChart P S '' sourceSolid = sourceSolid := by
  have rp : P.raw ⁻¹' body (P.depth+3) colourThree.val = sourceSolid := by rw [← pR,P.raw.injective.preimage_image]
  have rs : S.raw ⁻¹' body (P.depth+3) colourThree.val = sourceSolid := by rw [same,← sR,S.raw.injective.preimage_image]
  exact (congrArg (fun A : Set E3 => changeChart P S '' A) rp.symm).trans ((chart_image P S _).trans rs)

private def conjugate (u w : E3 ≃ₜ E3) : E3 ≃ₜ E3 := (u.symm.trans w).trans u

private theorem conjugate_image (u w : E3 ≃ₜ E3) (A : Set E3) :
    conjugate u w '' (u '' A) = u '' (w '' A) := by
  rw [Set.image_image,Set.image_image]
  apply Set.EqOn.image_eq
  intro x _
  change u (w (u.symm (u x))) = u (w x)
  rw [u.symm_apply_apply]

private def rebaseStep (P S : State) (b : Step P) : Step S where
  length := b.length
  positive := b.positive
  edit := conjugate (changeChart P S) b.edit
  holds s := by
    let u := changeChart P S
    have pair : u '' P.cell s = S.cell s := chart_image P S _
    calc
      _ = conjugate u b.edit '' (u '' P.cell s) := congrArg (fun A : Set E3 => conjugate u b.edit '' A) pair.symm
      _ = u '' (b.edit '' P.cell s) := conjugate_image _ _ _
      _ = S.cell s := by rw [b.holds s,pair]

private theorem rebase_cell (g : Ambient) (P S : State) (b : Step P) (s : ValidAddress) :
    (next g S (rebaseStep P S b)).cell s = changeChart P S '' (next g P b).cell s := by
  let u := changeChart P S
  have pre : u '' preliminary g P b.length s = preliminary g S b.length s :=
    chart_image P S ((power g b.length) ⁻¹' body 3 s.val)
  rw [next_cell,next_cell]
  change conjugate u b.edit '' preliminary g S b.length s = u '' (b.edit '' preliminary g P b.length s)
  rw [← pre,conjugate_image]

/-- All reader, face-incidence and finite trace instances are in the
canonical coordinates only. The mesh and compact request are pulled back
before invoking the single finite block operation. -/
theorem canonical_operation {g : Ambient} (hg : Advances g)
    (tables : ∀ d : ℕ, Nonempty (Geometry g (canonical g d))) : FiniteOperation g := by
  intro S sR k
  let P := canonical g S.depth
  let u := changeChart P S
  have pR : Root P := canonical_root hg _
  have rootMap : u '' sourceSolid = sourceSolid := rebase_root P S rfl pR sR
  have intMap : u '' interior sourceSolid = interior sourceSolid :=
    (u.image_interior _).trans (congrArg interior rootMap)
  have frMap : u '' frontier sourceSolid = frontier sourceSolid :=
    (u.image_frontier _).trans (congrArg frontier rootMap)
  let K := u.symm '' request k
  have cK : IsCompact K := (request_compact k).image u.symm.continuous
  have inK : K ⊆ interior sourceSolid := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨w,hw,ew⟩ := intMap.symm.subset (request_interior k hx)
    simpa only [← ew,u.symm_apply_apply] using hw
  let ε := budget (k+1)
  have ep : 0 < ε := show 0 < (1/2 : ℝ)^(k+1) by positivity
  obtain ⟨R,_,rad⟩ := source_compact.isBounded.exists_pos_norm_le
  let L := closedBall (0 : E3) (R+1)
  obtain ⟨η,hη,modulus⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : E3) (R+1)).uniformContinuousOn_of_continuous u.continuous.continuousOn) ε ep
  let δ := min 1 (η/2)
  have hδ : 0 < δ := lt_min zero_lt_one (half_pos hη)
  obtain ⟨spec⟩ := tables S.depth
  obtain ⟨b,faces,safe⟩ := block hg P pR spec K cK inK hδ
  let c := rebaseStep P S b
  let T := next g P b
  let U := next g S c
  have cell (s : ValidAddress) : U.cell s = u '' T.cell s := rebase_cell g P S b s
  refine ⟨c,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := frMap.symm.subset hy
    obtain ⟨s,t,hxpair,small⟩ := faces x hx
    have pair : U.cell s ∩ U.cell t = u '' (T.cell s ∩ T.cell t) := by
      rw [cell,cell,image_pair _ u.injective]
    have near {v : E3} (hv : v ∈ T.cell s ∩ T.cell t) : v ∈ L := by
      have bound := (small v hv x hxpair).trans (min_le_left _ _)
      have rx := rad x (source_compact.isClosed.closure_eq.subset (frontier_subset_closure hx))
      apply mem_closedBall.mpr
      calc
        dist v 0 ≤ dist v x + dist x 0 := dist_triangle _ _ _
        _ ≤ 1+R := add_le_add bound (by simpa only [dist_zero_right] using rx)
        _ = R+1 := add_comm _ _
    refine ⟨s,t,pair.symm.subset ⟨x,hxpair,rfl⟩,?_⟩
    intro v hv w hw
    obtain ⟨v',hvs,rfl⟩ := pair.subset hv
    obtain ⟨w',hws,rfl⟩ := pair.subset hw
    apply (modulus v' (near hvs) w' (near hws) ?_).le
    exact ((small v' hvs w' hws).trans (min_le_right _ _)).trans_lt (half_lt_self hη)
  · intro x hx
    have hpre : u.symm x ∈ K := ⟨x,hx,rfl⟩
    obtain ⟨s,mem,sub⟩ := safe (u.symm x) hpre
    exact ⟨s,(cell s).symm.subset ⟨u.symm x,mem,u.apply_symm_apply x⟩,
      (cell s).subset.trans ((Set.image_mono sub).trans intMap.subset)⟩

/-- Existence of the requested actual ambient homeomorphisms at a
strictly increasing cofinal sequence of literal substitution depths. -/
theorem exists_literal_sequence {g : Ambient} (hg : Advances g)
    (tables : ∀ d : ℕ, Nonempty (Geometry g (canonical g d))) :
    ∃ (f : ℕ → E3 ≃ₜ E3) (depth : ℕ → ℕ),
    (∀ x, f 0 x = x) ∧ depth 0 = 0 ∧ StrictMono depth ∧ Tendsto depth atTop atTop ∧
    (∀ a (s : ValidAddress) n, a ≤ n → f n '' modelCell f depth a s =
      physicalNormalized s.val (depth n-depth a+3) (depth a)) ∧
    (∀ a x, x ∈ frontier sourceSolid → ∃ s t : ValidAddress,
      x ∈ modelCell f depth a s ∩ modelCell f depth a t ∧
      ∀ u ∈ modelCell f depth a s ∩ modelCell f depth a t,
      ∀ v ∈ modelCell f depth a s ∩ modelCell f depth a t, dist u v ≤ budget a) ∧
    (∀ x ∈ interior sourceSolid, ∃ (a : ℕ) (s : ValidAddress),
      x ∈ modelCell f depth a s ∧ modelCell f depth a s ⊆ interior sourceSolid) :=
  exists_sequence hg (canonical_operation hg tables)

theorem original_closed_three_ball_of_canonical_tables {g : Ambient} (hg : Advances g)
    (tables : ∀ d : ℕ, Nonempty (Geometry g (canonical g d))) : Goals.ClosedThreeBall := by
  obtain ⟨f,d,f0,d0,_,cofinal,body,faces,protect⟩ := exists_literal_sequence hg tables
  exact original_closed_three_ball_of_three_stage_conditions f f0 d d0 cofinal body budget
    budget_tendsto faces protect

end RauzyN4.R148AdaptiveCanonicalTransport
