import RauzyN4.OriginalFaithfulSlabPL
import RauzyN4.OriginalFaithfulTailCrossStageCollar
import RauzyN4.RelativeRegularClosedCover

/-! The actual closed cover of an earlier faithful tail by its compact
slab and the later faithful tail.  All sides are literal subspaces, with
the same later coordinate boundary as the collar source. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalFaithfulEndSystem

open SphericalCoreDomains FiniteCapDecomposition OriginalPLSurfaceCore
open OriginalSurfaceCoreExhaustion OriginalComplementComponents
open OriginalIncompressibleEndSurfaces OriginalFaithfulTailCollar

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
local instance slabCoverDecidableEq : DecidableEq R3Coordinates := Classical.decEq _

variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}
  {hp : p ∉ O}

private def nestedHomeomorph {X : Type*} [TopologicalSpace X]
    {A U : Set X} (hAU : A ⊆ U) :
    ((Subtype.val : U → X) ⁻¹' A) ≃ₜ A where
  toFun := fun x => ⟨x.val.val, x.property⟩
  invFun := fun x => ⟨⟨x.val, hAU x.property⟩, x.property⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

def System.closedTailWithinHomeomorph (d : System O hO p hp) (j : ℕ) (i : Index O) :
    d.closedTailWithin j i ≃ₜ d.closedTail j i :=
  (Topology.IsEmbedding.subtypeVal.homeomorphImage (d.closedTailWithin j i)).trans
    (Homeomorph.setCongr (d.closedTailWithin_image j i))

/-- This uses the genuine previously constructed collar-side path
connectedness, not the false assertion that arbitrary closures preserve it. -/
theorem System.closedTailWithin_pathConnected (d : System O hO p hp)
    (j : ℕ) (i : Index O) : IsPathConnected (d.closedTailWithin j i) := by
  have hpc : IsPathConnected (d.closedTail j i) := by
    change IsPathConnected (originalTailClosure (d.core j i))
    rw [← original_right_image (d.core j i) (d.newIndex j i)
      (d.frontier_eq_root_union_new j i) (d.new_disjoint_root j i)]
    exact (right_pathConnected (d.core j i) (d.newIndex j i)
      (d.frontier_eq_root_union_new j i) (d.new_disjoint_root j i)).image
        ((coordinateChart_open p).continuous.comp continuous_subtype_val)
  have hTO : d.closedTail j i ⊆ O := by
    rintro x ⟨y, hy, rfl⟩
    exact y.property
  have h := hpc.preimage_coe hTO
  rw [← d.closedTailWithin_image j i] at h
  simpa only [preimage_image_eq _ Subtype.val_injective] using h

def System.slabLeftWithinTail (d : System O hO p hp) (j k : ℕ) (i : Index O) :
    Set (d.closedTailWithin j i) :=
  (Subtype.val : d.closedTailWithin j i → O) ⁻¹' d.slabWithin j k i

def System.slabRightWithinTail (d : System O hO p hp) (j k : ℕ) (i : Index O) :
    Set (d.closedTailWithin j i) :=
  (Subtype.val : d.closedTailWithin j i → O) ⁻¹' d.closedTailWithin k i

theorem System.slabWithin_subset_closedTailWithin (d : System O hO p hp)
    (j k : ℕ) (i : Index O) : d.slabWithin j k i ⊆ d.closedTailWithin j i :=
  fun _ hx => hx.1

theorem System.closedTailWithin_subset_of_lt (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O) :
    d.closedTailWithin k i ⊆ d.closedTailWithin j i :=
  (d.strict_tail_nesting hjk i).trans subset_closure

def System.slabLeftHomeomorph (d : System O hO p hp) (j k : ℕ) (i : Index O) :
    d.slabLeftWithinTail j k i ≃ₜ d.slab j k i :=
  (nestedHomeomorph (d.slabWithin_subset_closedTailWithin j k i)).trans
    (Topology.IsEmbedding.subtypeVal.homeomorphImage (d.slabWithin j k i))

def System.slabRightHomeomorph (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O) :
    d.slabRightWithinTail j k i ≃ₜ d.closedTail k i :=
  (nestedHomeomorph (d.closedTailWithin_subset_of_lt hjk i)).trans
    (d.closedTailWithinHomeomorph k i)

theorem System.slabLeftWithinTail_pathConnected (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O) :
    IsPathConnected (d.slabLeftWithinTail j k i) :=
  (d.slabWithin_pathConnected hjk i).preimage_coe
    (d.slabWithin_subset_closedTailWithin j k i)

theorem System.slabRightWithinTail_pathConnected (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O) :
    IsPathConnected (d.slabRightWithinTail j k i) :=
  (d.closedTailWithin_pathConnected k i).preimage_coe
    (d.closedTailWithin_subset_of_lt hjk i)

theorem System.coordinateBoundaryToEarlierTailWithin_range (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O) :
    Set.range (d.coordinateBoundaryToEarlierTailWithin hjk i) =
      (Subtype.val : d.closedTailWithin j i → O) ⁻¹' d.boundaryWithin k i := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.val, y.property, rfl⟩
  · intro hx
    obtain ⟨y, hy, he⟩ := hx
    refine ⟨⟨y, hy⟩, ?_⟩
    apply Subtype.ext
    exact Subtype.ext he

theorem System.slabRight_eq_closure_left_compl (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O) :
    closure (d.slabLeftWithinTail j k i)ᶜ = d.slabRightWithinTail j k i := by
  have hpc : (d.slabLeftWithinTail j k i)ᶜ =
      (Subtype.val : d.closedTailWithin j i → O) ⁻¹' d.openTailWithin k i := by
    ext x
    constructor
    · intro hx
      by_contra hn
      exact hx ⟨x.property, hn⟩
    · intro hx hP
      exact hP.2 hx
  have hUT : d.openTailWithin k i ⊆ d.closedTailWithin j i :=
    subset_closure.trans (d.closedTailWithin_subset_of_lt hjk i)
  have himg : (Subtype.val : d.closedTailWithin j i → O) ''
      ((Subtype.val : d.closedTailWithin j i → O) ⁻¹' d.openTailWithin k i) =
        d.openTailWithin k i := by
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr hUT]
  calc
    closure (d.slabLeftWithinTail j k i)ᶜ =
        (Subtype.val : d.closedTailWithin j i → O) ⁻¹'
          closure (d.openTailWithin k i) := by
      rw [hpc]
      ext x
      rw [closure_subtype, himg]
      rfl
    _ = d.slabRightWithinTail j k i := rfl

/-- The earlier boundary lies in the relative interior of the slab;
the later boundary lies in the ambient interior of the earlier tail. -/
theorem System.slab_relative_frontier_data (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O) :
    ((Subtype.val : d.closedTailWithin j i → O) ⁻¹' d.boundaryWithin j i ⊆
      interior (d.slabLeftWithinTail j k i)) ∧
      d.boundaryWithin k i ⊆ interior (d.closedTailWithin j i) := by
  constructor
  · have hQ : IsClosed (d.slabRightWithinTail j k i) :=
      isClosed_closure.preimage continuous_subtype_val
    have hQP : (d.slabRightWithinTail j k i)ᶜ ⊆ d.slabLeftWithinTail j k i := by
      intro x hx
      exact ⟨x.property, fun hk => hx (subset_closure hk)⟩
    intro x hx
    apply interior_maximal hQP hQ.isOpen_compl
    intro hk
    have hf : x.val ∈ frontier (d.openTailWithin j i) :=
      (d.frontier_openTailWithin j i).symm.subset hx
    exact hf.2 ((d.openTailWithin_open j i).interior_eq.symm.subset
      (d.strict_tail_nesting hjk i hk))
  · intro x hx
    rw [d.interior_closedTailWithin j i]
    apply d.strict_tail_nesting hjk i
    exact (show IsClosed (d.closedTailWithin k i) from isClosed_closure).frontier_subset
      ((d.frontier_closedTailWithin k i).symm.subset hx)

/-- Every closed-cover hypothesis is proved for the same literal slab,
later tail, and actual coordinate boundary map. -/
theorem System.slab_actual_closed_cover (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O) :
    d.slabLeftWithinTail j k i ∪ d.slabRightWithinTail j k i = univ ∧
      d.slabLeftWithinTail j k i ∩ d.slabRightWithinTail j k i =
        Set.range (d.coordinateBoundaryToEarlierTailWithin hjk i) ∧
      closure (d.slabLeftWithinTail j k i \ d.slabRightWithinTail j k i) =
        d.slabLeftWithinTail j k i ∧
      closure (d.slabRightWithinTail j k i \ d.slabLeftWithinTail j k i) =
        d.slabRightWithinTail j k i := by
  obtain ⟨hS, hB⟩ := d.slab_relative_frontier_data hjk i
  obtain ⟨hc, hm, hl, hr⟩ := RelativeRegularClosedCover.subtype_closed_cover
    (d.slabWithin_subset_closedTailWithin j k i) (d.slabWithin_regular hjk i)
    (d.slabWithin_frontier hjk i) hS hB
  change d.slabLeftWithinTail j k i ∪ closure (d.slabLeftWithinTail j k i)ᶜ = univ at hc
  change d.slabLeftWithinTail j k i ∩ closure (d.slabLeftWithinTail j k i)ᶜ = _ at hm
  change closure (d.slabLeftWithinTail j k i \ closure (d.slabLeftWithinTail j k i)ᶜ) =
    d.slabLeftWithinTail j k i at hl
  change closure (closure (d.slabLeftWithinTail j k i)ᶜ \ d.slabLeftWithinTail j k i) =
    closure (d.slabLeftWithinTail j k i)ᶜ at hr
  rw [d.slabRight_eq_closure_left_compl hjk i] at hc hm hl hr
  refine ⟨hc, ?_, hl, hr⟩
  exact hm.trans ((RelativeRegularClosedCover.range_subtype_inclusion
    (hB.trans interior_subset)).trans (d.coordinateBoundaryToEarlierTailWithin_range hjk i).symm)

end RauzyN4.OriginalFaithfulEndSystem
