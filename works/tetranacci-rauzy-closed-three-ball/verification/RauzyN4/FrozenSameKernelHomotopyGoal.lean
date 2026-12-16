import RauzyN4.CompletionEndCaptureCertified
import RauzyN4.R148ClosedSideControlledFilling
import DifferentialGeometry.Topology.FundamentalGroup.Nullhomotopy

noncomputable section
open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.SameKernelHomotopyGoal
open R148ActualEuclideanBoundarySphere R148ActualClosedSideANE
set_option autoImplicit false
set_option Elab.async false

/-- Uniform tolerance is chosen from the compact reference image and fixed
relative neighborhood, BEFORE the source space or either replacement map.
No homotopy or nullhomotopy of the replacement is an input. -/
def CompactWholeMapHomotopyGoal : Prop :=
  ∀ (K : Set Space3), ANR.NeighborhoodRetraction (subspaceInclusion K) →
  ∀ (O : Set Space3), IsOpen O →
  ∀ (C : Set Space3), IsCompact C → C ⊆ K ∩ O →
  ∃ δ : ℝ, 0 < δ ∧
    ∀ (X : Type) [TopologicalSpace X] (f g : C(X, ↥(K ∩ O))),
      (∀ x, (f x : Space3) ∈ C) →
      (∀ x, dist (g x : Space3) (f x : Space3) < δ) →
      ∃ H : f.Homotopy g,
        ∀ (t : unitInterval) (x : X), f x = g x → H (t,x) = f x

def closedSide (inside : Bool) : Set Space3 :=
  if inside then euclideanTile else closure euclideanOutside

def openSide (inside : Bool) : Set Space3 :=
  if inside then euclideanInside else euclideanOutside

theorem openSide_subset_closedSide (inside : Bool) : openSide inside ⊆ closedSide inside := by
  cases inside with
  | false => exact subset_closure
  | true =>
    change euclideanInside ⊆ euclideanTile
    rw [euclideanInside_eq_interior]
    exact interior_subset

def localInclusion (inside : Bool) (O : Set Space3) :
    C(↥(openSide inside ∩ O), ↥(closedSide inside ∩ O)) :=
  ⟨Set.inclusion (inter_subset_inter_left O (openSide_subset_closedSide inside)),
    continuous_inclusion _⟩

/-- The same actual disk image fixes one tolerance for every replacement
space, genus, based loop and connector. No filling of a loop in the OPEN
side is asserted. The fixed kernel is that of this literal inclusion. -/
def OriginalDiskReplacementGoal : Prop :=
  ∀ (inside : Bool) (O : Set Space3), IsOpen O →
  ∀ D : C(PathDisk.Disk, ↥(closedSide inside ∩ O)),
  ∃ δ : ℝ, 0 < δ ∧
    ∀ (X : Type) [TopologicalSpace X] (r : C(X, PathDisk.Disk))
      (h : C(X, ↥(openSide inside ∩ O))),
      (∀ x, dist (h x : Space3) (D (r x) : Space3) < δ) →
      ∃ H : (D.comp r).Homotopy ((localInclusion inside O).comp h),
        (∀ (t : unitInterval) (x : X),
          D (r x) = localInclusion inside O (h x) → H (t,x) = D (r x)) ∧
        ((localInclusion inside O).comp h).Nullhomotopic ∧
        ∀ (x : X) (g : FundamentalGroup X x),
          FundamentalGroup.map (localInclusion inside O) (h x)
            (FundamentalGroup.map h x g) = 1

end RauzyN4.SameKernelHomotopyGoal
