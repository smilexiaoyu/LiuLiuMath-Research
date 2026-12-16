import RauzyN4.FiniteEndCompletion
import RauzyN4.OriginalFaithfulSlabGeometry
import RauzyN4.OriginalFaithfulCrossEndSeparation
import RauzyN4.OriginalClosedBranchFG

/-!
The SAME selected faithful system splits the original domain into a concrete
compact central piece and its finitely many literal closed tails.  This pays
the finite assembly step once those actual tails have boundary completions.
No completion or product of a tail is asserted by this module.
-/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalFaithfulEndSystem
open SphericalCoreDomains FiniteCapDecomposition OriginalPLSurfaceCore
open OriginalSurfaceCoreExhaustion OriginalComplementComponents
open OriginalIncompressibleEndSurfaces OriginalFaithfulTailCollar
open CompletionGluing CompletionBoundaryCharts OriginalCleanEndExhaustion

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
local instance faithfulCompletionDecidableEq : DecidableEq R3Coordinates := Classical.decEq _
local instance faithfulCompletionLocallyPathConnected : LocallyPathConnectedSpace SphereThree :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree

variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}
  {hp : p ∉ O}

def System.centralWithin (d : System O hO p hp) (j : ℕ) : Set O :=
  (⋃ i : Index O, d.openTailWithin j i)ᶜ

theorem System.centralWithin_closed (d : System O hO p hp) (j : ℕ) :
    IsClosed (d.centralWithin j) :=
  (isOpen_iUnion (fun i => d.openTailWithin_open j i)).isClosed_compl

theorem System.centralWithin_compact (d : System O hO p hp) (j : ℕ) :
    IsCompact (d.centralWithin j) := by
  letI := OriginalFiniteEnds.actualComplementFinite O hO
  let C := sequence O hO p hp (d.stage j)
  let D := OriginalCleanEndExhaustion.clean C hp
  let B := D.carrier ∪ ⋃ i : Index O, d.original j i
  have hB : IsCompact B :=
    (core_compact D).union (isCompact_iUnion (fun i => d.original_compact j i))
  have hBO : B ⊆ O :=
    union_subset D.inside (iUnion_subset (fun i => d.original_subset_domain j i))
  apply (OriginalOuterExhaustionGeometry.compact_relative_carrier O B hB hBO).of_isClosed_subset
    (d.centralWithin_closed j)
  intro x hx
  by_cases hD : x.val ∈ D.carrier
  · exact Or.inl hD
  · right
    have hpart := OriginalClosedBranchFG.clean_closed_exterior_partition D
      (OriginalCleanEndExhaustion.clean_filling_fixed C hp)
    have hext : x.val ∈ O ∩ (interior D.carrier)ᶜ :=
      ⟨x.property, fun hi => hD (interior_subset hi)⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hpart.subset hext)
    have hiC : x.val ∈ closedEndBranch C i := by
      simpa only [D, OriginalCleanEndExhaustion.clean_closed_branch] using hi
    apply mem_iUnion.mpr
    refine ⟨i, ?_⟩
    by_contra hn
    apply hx
    exact mem_iUnion.mpr ⟨i, hiC, hn⟩

theorem System.closedTailWithin_disjoint_of_ne_end (d : System O hO p hp)
    (j k : ℕ) {i l : Index O} (hil : i ≠ l) :
    Disjoint (d.closedTailWithin j i) (d.closedTailWithin k l) := by
  apply disjoint_left.mpr
  intro x hx hy
  exact disjoint_left.mp (d.closedTail_disjoint_of_ne_end j k hil)
    ⟨x, hx, rfl⟩ ⟨x, hy, rfl⟩

theorem System.centralWithin_union_tails (d : System O hO p hp) (j : ℕ) :
    d.centralWithin j ∪ (⋃ i : Index O, d.closedTailWithin j i) = univ := by
  apply Set.eq_univ_of_forall
  intro x
  by_cases hx : x ∈ d.centralWithin j
  · exact Or.inl hx
  · right
    have hu : x ∈ ⋃ i : Index O, d.openTailWithin j i := by
      by_contra h
      exact hx h
    obtain ⟨i, hi⟩ := mem_iUnion.mp hu
    exact mem_iUnion.mpr ⟨i, subset_closure hi⟩

theorem System.centralWithin_inter_tail (d : System O hO p hp)
    (j : ℕ) (i : Index O) :
    d.centralWithin j ∩ d.closedTailWithin j i = d.boundaryWithin j i := by
  rw [← d.frontier_openTailWithin j i, frontier,
    (d.openTailWithin_open j i).interior_eq]
  apply Subset.antisymm
  · intro x hx
    exact ⟨hx.2, fun hi => hx.1 (mem_iUnion.mpr ⟨i, hi⟩)⟩
  · intro x hx
    refine ⟨?_, hx.1⟩
    intro hu
    obtain ⟨l, hl⟩ := mem_iUnion.mp hu
    by_cases hil : i = l
    · subst l
      exact hx.2 hl
    · exact disjoint_left.mp (d.closedTailWithin_disjoint_of_ne_end j j hil)
        hx.1 (subset_closure hl)

def System.completionClosedTailWithinHomeomorph (d : System O hO p hp)
    (j : ℕ) (i : Index O) : d.closedTailWithin j i ≃ₜ d.closedTail j i :=
  ((Topology.IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : O → SphereThree)).homeomorphImage
    (d.closedTailWithin j i)).trans
      (Homeomorph.setCongr (d.closedTailWithin_image j i))

theorem System.completion_of_closedTail_completions (d : System O hO p hp) (j : ℕ)
    (hc : ∀ i : Index O, HasBoundaryCompletion (d.closedTail j i)) :
    HasBoundaryCompletion O := by
  letI := OriginalFiniteEnds.actualComplementFinite O hO
  apply FiniteEndCompletion.compact_core_and_finite_ends
    (d.closedTailWithin j) (d.centralWithin j) (d.centralWithin_compact j)
    (fun _ => isClosed_closure)
    (fun _ _ hil => d.closedTailWithin_disjoint_of_ne_end j j hil)
    (d.centralWithin_union_tails j)
  intro i
  obtain ⟨c, bc⟩ := hc i
  let e := d.completionClosedTailWithinHomeomorph j i
  exact ⟨c.along e, boundaryCharts_along halfInterior c e bc⟩

end RauzyN4.OriginalFaithfulEndSystem
