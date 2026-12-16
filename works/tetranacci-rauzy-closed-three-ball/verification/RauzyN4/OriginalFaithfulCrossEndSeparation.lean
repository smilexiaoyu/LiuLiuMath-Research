import RauzyN4.OriginalFaithfulEndBoundaries
import RauzyN4.OriginalClosedBranchFG
import RauzyN4.OriginalSelectedEndNesting

/-!
Different original end labels remain disjoint at arbitrary selected stages.
All containments are in the original sphere; every selected object lies in
the same labelled closed branch of the initial stage of the actual system.
For cores and new surfaces this combines with same-end stage separation.
Closed tails at different stages of the same end are nested, so no such
pairwise-disjoint assertion is made for that family.
-/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalFaithfulEndSystem

open SphericalCoreDomains FiniteCapDecomposition OriginalPLSurfaceCore
open OriginalSurfaceCoreExhaustion OriginalComplementComponents
open OriginalIncompressibleEndSurfaces

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
local instance crossEndSeparationLocallyPathConnected : LocallyPathConnectedSpace SphereThree :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
local instance crossEndSeparationDecidableEq : DecidableEq R3Coordinates := Classical.decEq _

variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}
  {hp : p ∉ O}

theorem System.branch_subset_initial (d : System O hO p hp) (j : ℕ) (i : Index O) :
    closedEndBranch (sequence O hO p hp (d.stage j)) i ⊆
      closedEndBranch (sequence O hO p hp (d.stage 0)) i :=
  OriginalSelectedEndNesting.original_closed_branch_antitone _ _
    (sequence_mono O hO p hp (d.stage_strict.monotone (Nat.zero_le j))) i

theorem System.original_subset_initial_branch (d : System O hO p hp)
    (j : ℕ) (i : Index O) :
    d.original j i ⊆ closedEndBranch (sequence O hO p hp (d.stage 0)) i :=
  (d.core j i).originalInside.trans (d.branch_subset_initial j i)

theorem System.closedTail_subset_initial_branch (d : System O hO p hp)
    (j : ℕ) (i : Index O) :
    d.closedTail j i ⊆ closedEndBranch (sequence O hO p hp (d.stage 0)) i :=
  (d.closedTail_subset_branch j i).trans (d.branch_subset_initial j i)

theorem System.newSurface_subset_initial_branch (d : System O hO p hp)
    (j : ℕ) (i : Index O) :
    d.newSurface j i ⊆ closedEndBranch (sequence O hO p hp (d.stage 0)) i :=
  (d.new_surface_subset_original j i).trans (d.original_subset_initial_branch j i)

theorem System.branches_disjoint_of_ne_end (d : System O hO p hp)
    (j k : ℕ) {i l : Index O} (hil : i ≠ l) :
    Disjoint (closedEndBranch (sequence O hO p hp (d.stage j)) i)
      (closedEndBranch (sequence O hO p hp (d.stage k)) l) :=
  (OriginalClosedBranchFG.branches_disjoint
    (sequence O hO p hp (d.stage 0)) hil).mono
      (d.branch_subset_initial j i) (d.branch_subset_initial k l)

theorem System.original_disjoint_of_ne_end (d : System O hO p hp)
    (j k : ℕ) {i l : Index O} (hil : i ≠ l) :
    Disjoint (d.original j i) (d.original k l) :=
  (d.branches_disjoint_of_ne_end j k hil).mono
    (d.core j i).originalInside (d.core k l).originalInside

theorem System.closedTail_disjoint_of_ne_end (d : System O hO p hp)
    (j k : ℕ) {i l : Index O} (hil : i ≠ l) :
    Disjoint (d.closedTail j i) (d.closedTail k l) :=
  (d.branches_disjoint_of_ne_end j k hil).mono
    (d.closedTail_subset_branch j i) (d.closedTail_subset_branch k l)

theorem System.newSurface_disjoint_of_ne_end (d : System O hO p hp)
    (j k : ℕ) {i l : Index O} (hil : i ≠ l) :
    Disjoint (d.newSurface j i) (d.newSurface k l) :=
  (d.original_disjoint_of_ne_end j k hil).mono
    (d.new_surface_subset_original j i) (d.new_surface_subset_original k l)

theorem System.original_disjoint_closedTail_of_ne_end (d : System O hO p hp)
    (j k : ℕ) {i l : Index O} (hil : i ≠ l) :
    Disjoint (d.original j i) (d.closedTail k l) :=
  (d.branches_disjoint_of_ne_end j k hil).mono
    (d.core j i).originalInside (d.closedTail_subset_branch k l)

theorem System.original_disjoint_newSurface_of_ne_end (d : System O hO p hp)
    (j k : ℕ) {i l : Index O} (hil : i ≠ l) :
    Disjoint (d.original j i) (d.newSurface k l) :=
  (d.original_disjoint_of_ne_end j k hil).mono Subset.rfl
    (d.new_surface_subset_original k l)

theorem System.newSurface_disjoint_closedTail_of_ne_end (d : System O hO p hp)
    (j k : ℕ) {i l : Index O} (hil : i ≠ l) :
    Disjoint (d.newSurface j i) (d.closedTail k l) :=
  (d.original_disjoint_closedTail_of_ne_end j k hil).mono
    (d.new_surface_subset_original j i) Subset.rfl

/-- The complete family of selected cores, including all stages and end
labels, is pairwise disjoint. -/
theorem System.original_total_pairwise_disjoint (d : System O hO p hp) :
    Pairwise (fun a b : ℕ × Index O =>
      Disjoint (d.original a.1 a.2) (d.original b.1 b.2)) := by
  rintro ⟨j, i⟩ ⟨k, l⟩ hne
  by_cases hil : i = l
  · subst l
    have hjk : j ≠ k := by
      intro h
      apply hne
      cases h
      rfl
    exact d.original_pairwise_disjoint i hjk
  · exact d.original_disjoint_of_ne_end j k hil

/-- Every actual new boundary surface is disjoint from every other one,
whether the stage, the original end label, or both differ. -/
theorem System.newSurfaces_total_pairwise_disjoint (d : System O hO p hp) :
    Pairwise (fun a b : ℕ × Index O =>
      Disjoint (d.newSurface a.1 a.2) (d.newSurface b.1 b.2)) := by
  intro a b hab
  exact (d.original_total_pairwise_disjoint hab).mono
    (d.new_surface_subset_original a.1 a.2) (d.new_surface_subset_original b.1 b.2)

end RauzyN4.OriginalFaithfulEndSystem
