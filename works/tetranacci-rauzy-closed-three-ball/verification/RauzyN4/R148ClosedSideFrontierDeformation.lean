import RauzyN4.R148ActualClosedSideANE
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic

/-! A genuine whole-frontier neighborhood deformation in EACH entire actual
closed side, built from the existing boundary and closed-side retractions.

The homotopy starts at literal inclusion, ends at the SAME boundary
retraction, fixes the ENTIRE frontier at every time, and takes all values in
the specified entire closed side.  A compact-time tube is proved internally.

The homotopy need not stay in its selected source neighborhood.  No global
NDR function, cofibration conclusion, collar/product structure, open-side
avoidance, local flatness, tameness or ball theorem is asserted here. -/

noncomputable section
open Set Topology

namespace RauzyN4.R148ClosedSideFrontierDeformation

open R148ActualEuclideanBoundarySphere R148ActualClosedSideANE

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

/-- Full-parameter segments to the supplied retraction of a subspace. -/
def retractionSegments (S V : Set Space3) (r : C(V, S)) :
    C(V × unitInterval, Space3) where
  toFun z := (1 - (z.2 : ℝ)) • (z.1 : Space3) + (z.2 : ℝ) • (r z.1 : Space3)
  continuous_toFun := by fun_prop

/-- The compact interval makes the set of points with ALL segment values
in an open N open.  Its ambient image is open because V is open.  The whole
S lies there by the fixed-point law, without a caller tube certificate. -/
theorem exists_open_segment_neighborhood (S V : Set Space3) (hV : IsOpen V)
    (hSV : S ⊆ V) (r : C(V, S))
    (hr : ∀ s : S, r ⟨s.val, hSV s.property⟩ = s)
    (N : Set Space3) (hN : IsOpen N) (hSN : S ⊆ N) :
    ∃ U : Set Space3, IsOpen U ∧ S ⊆ U ∧ ∃ hUV : U ⊆ V,
      ∀ (t : unitInterval) (x : U),
        (1 - (t : ℝ)) • (x : Space3) +
          (t : ℝ) • (r ⟨x.val, hUV x.property⟩ : Space3) ∈ N := by
  let family : C(V, C(unitInterval, Space3)) := (retractionSegments S V r).curry
  let W : Set V := family ⁻¹' {f : C(unitInterval, Space3) | range f ⊆ N}
  have hW : IsOpen W :=
    (ContinuousMap.isOpen_setOfPred_range_subset hN).preimage family.continuous
  have hSW (s : S) : (⟨s.val, hSV s.property⟩ : V) ∈ W := by
    change range (family ⟨s.val, hSV s.property⟩) ⊆ N
    rintro y ⟨t, rfl⟩
    change (1 - (t : ℝ)) • (s : Space3) +
      (t : ℝ) • (r ⟨s.val, hSV s.property⟩ : Space3) ∈ N
    rw [hr s, ← add_smul, sub_add_cancel, one_smul]
    exact hSN s.property
  let U : Set Space3 := (Subtype.val : V → Space3) '' W
  have hU : IsOpen U := hV.isOpenEmbedding_subtypeVal.isOpenMap W hW
  have hSU : S ⊆ U := by
    intro x hx
    exact ⟨⟨x, hSV hx⟩, hSW ⟨x, hx⟩, rfl⟩
  have hUV : U ⊆ V := by
    rintro x ⟨y, _, rfl⟩
    exact y.property
  refine ⟨U, hU, hSU, hUV, ?_⟩
  intro t x
  obtain ⟨y, hy, he⟩ := x.property
  have hxy : (⟨x.val, hUV x.property⟩ : V) = y := Subtype.ext he.symm
  rw [hxy, ← he]
  exact hy ⟨t, rfl⟩

/-- Actual data, not an unproved NDR/cofibration assumption.  The target of
the homotopy is the WHOLE closed side K; its source is K ∩ neighborhood. -/
structure FrontierNeighborhoodDeformation (K : Set Space3) where
  boundary_subset : euclideanBoundary ⊆ K
  neighborhood : Set Space3
  isOpen_neighborhood : IsOpen neighborhood
  contains_boundary : euclideanBoundary ⊆ neighborhood
  boundary_retraction : C(neighborhood, euclideanBoundary)
  boundary_fixed : ∀ s : euclideanBoundary,
    boundary_retraction ⟨s.val, contains_boundary s.property⟩ = s
  homotopy : C(unitInterval × ↥(K ∩ neighborhood), K)
  starts_at_inclusion : ∀ x : ↥(K ∩ neighborhood),
    homotopy (0, x) = ⟨x.val, x.property.1⟩
  ends_at_boundary : ∀ x : ↥(K ∩ neighborhood),
    homotopy (1, x) =
      ⟨(boundary_retraction ⟨x.val, x.property.2⟩).val,
        boundary_subset (boundary_retraction ⟨x.val, x.property.2⟩).property⟩
  fixes_whole_boundary : ∀ (t : unitInterval) (s : euclideanBoundary),
    homotopy (t, ⟨s.val, ⟨boundary_subset s.property, contains_boundary s.property⟩⟩) =
      ⟨s.val, boundary_subset s.property⟩

/-- Both needed retractions exist on actual ambient open neighborhoods.
The boundary retraction is derived internally from the original frontier
ANR.  The actual specializations below supply CF's whole-side retractions. -/
theorem exists_frontier_neighborhood_deformation (K : Set Space3)
    (hSK : euclideanBoundary ⊆ K)
    (hKret : ANR.NeighborhoodRetraction (subspaceInclusion K)) :
    Nonempty (FrontierNeighborhoodDeformation K) := by
  obtain ⟨V, hV, hSV, rS, hrS⟩ := euclideanBoundary_neighborhoodRetraction
  have hSV' : euclideanBoundary ⊆ V := fun x hx => hSV ⟨x, hx⟩
  obtain ⟨N, hN, hKN, rK, hrK⟩ := hKret
  have hSN : euclideanBoundary ⊆ N := fun x hx => hKN ⟨x, hSK hx⟩
  obtain ⟨U, hU, hSU, hUV, hsegments⟩ :=
    exists_open_segment_neighborhood euclideanBoundary V hV hSV' rS hrS N hN hSN
  let toV : C(U, V) :=
    ⟨fun x => ⟨x.val, hUV x.property⟩, continuous_subtype_val.subtype_mk _⟩
  let b : C(U, euclideanBoundary) := rS.comp toV
  have hb (s : euclideanBoundary) : b ⟨s.val, hSU s.property⟩ = s := hrS s
  let L : C(unitInterval × ↥(K ∩ U), N) :=
    { toFun := fun z =>
        ⟨(1 - (z.1 : ℝ)) • (z.2 : Space3) +
          (z.1 : ℝ) • (b ⟨z.2.val, z.2.property.2⟩ : Space3),
          hsegments z.1 ⟨z.2.val, z.2.property.2⟩⟩
      continuous_toFun := by
        have ht : Continuous (fun z : unitInterval × ↥(K ∩ U) => (z.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        have hx : Continuous (fun z : unitInterval × ↥(K ∩ U) => (z.2 : Space3)) :=
          continuous_subtype_val.comp continuous_snd
        have hb' : Continuous (fun z : unitInterval × ↥(K ∩ U) =>
            (b ⟨z.2.val, z.2.property.2⟩ : Space3)) :=
          continuous_subtype_val.comp (b.continuous.comp
            ((continuous_subtype_val.comp continuous_snd).subtype_mk _))
        exact (((continuous_const.sub ht).smul hx).add (ht.smul hb')).subtype_mk _ }
  let H : C(unitInterval × ↥(K ∩ U), K) := rK.comp L
  refine ⟨⟨hSK, U, hU, hSU, b, hb, H, ?_, ?_, ?_⟩⟩
  · intro x
    have hL : L (0, x) = (⟨x.val, hKN ⟨x.val, x.property.1⟩⟩ : N) := by
      apply Subtype.ext
      simp [L]
    change rK (L (0, x)) = ⟨x.val, x.property.1⟩
    rw [hL]
    exact hrK ⟨x.val, x.property.1⟩
  · intro x
    let s : euclideanBoundary := b ⟨x.val, x.property.2⟩
    have hL : L (1, x) = (⟨s.val, hKN ⟨s.val, hSK s.property⟩⟩ : N) := by
      apply Subtype.ext
      simp [L, s]
    change rK (L (1, x)) = ⟨s.val, hSK s.property⟩
    rw [hL]
    exact hrK ⟨s.val, hSK s.property⟩
  · intro t s
    have hL : L (t, ⟨s.val, ⟨hSK s.property, hSU s.property⟩⟩) =
        (⟨s.val, hKN ⟨s.val, hSK s.property⟩⟩ : N) := by
      apply Subtype.ext
      change (1 - (t : ℝ)) • (s : Space3) +
        (t : ℝ) • (b ⟨s.val, hSU s.property⟩ : Space3) = (s : Space3)
      rw [hb s, ← add_smul, sub_add_cancel, one_smul]
    change rK (L (t, ⟨s.val, ⟨hSK s.property, hSU s.property⟩⟩)) =
      ⟨s.val, hSK s.property⟩
    rw [hL]
    exact hrK ⟨s.val, hSK s.property⟩

/-- Entire compact original closed side, no caller retraction or collar. -/
def euclideanTile_frontierDeformation : FrontierNeighborhoodDeformation euclideanTile :=
  Classical.choice (exists_frontier_neighborhood_deformation euclideanTile
    (by
      rw [euclideanBoundary_eq_frontier]
      exact euclideanTile_isClosed.frontier_subset)
    euclideanTile_neighborhoodRetraction)

/-- Entire noncompact original closed exterior side, with the same literal
whole frontier fixed for every homotopy parameter. -/
def closureOutside_frontierDeformation :
    FrontierNeighborhoodDeformation (closure euclideanOutside) :=
  Classical.choice (exists_frontier_neighborhood_deformation (closure euclideanOutside)
    boundary_subset_closureOutside closureOutside_neighborhoodRetraction)

theorem actual_closed_side_frontier_deformations :
    Nonempty (FrontierNeighborhoodDeformation euclideanTile) ∧
      Nonempty (FrontierNeighborhoodDeformation (closure euclideanOutside)) :=
  ⟨⟨euclideanTile_frontierDeformation⟩, ⟨closureOutside_frontierDeformation⟩⟩

end RauzyN4.R148ClosedSideFrontierDeformation
