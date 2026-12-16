import DifferentialGeometry.Topology.Homology.MayerVietorisExactness
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.TotallyDisconnectedZero
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Algebra.Indicator
import Mathlib.Tactic

/-!
Proof development, 2026-11-16. Verification status is recorded in the checkpoint receipts.

This file constructs a homological Phragmen--Brouwer path producer.
The ambient type is Type 0, which suffices for the open subspaces of S^3
needed in the sphere-side application.

The only homology hypothesis in the final producer is Subsingleton of the
actual original integral singular H_1(X).  The two input paths live in the
two given complements.  No path in their intersection, simple connectedness,
PL structure, collar, or side approximation is an input.

The H_0-to-path bridge uses a clopen path-component indicator to the actual
discrete integers and the existing totally-disconnected H_0 computation.
It is specialized to locally path connected spaces; this condition is
inherited by the actual open intersection in the application.

All source interfaces below were read from the current Mac source.  This
kernel verification and added-import closure audit are recorded separately.
There are no admitted declarations or claims of general sphere straightening.
-/

noncomputable section

open Set Topology CategoryTheory
open DifferentialGeometry.Topology DifferentialGeometry.Homology
open scoped ContinuousMap

namespace RauzyN4.BingHomologicalPB

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

variable {X : Type} [TopologicalSpace X]

/-- H_0 classes of actual vertices retain enough information to detect the
actual path component in a locally path connected space. -/
theorem joined_of_integralZeroVertexClass_eq [LocallyPathConnectedSpace X]
    {x y : X}
    (h : integralZeroChainClass (integralVertexChain x) =
      integralZeroChainClass (integralVertexChain y)) :
    Joined x y := by
  classical
  by_contra hxy
  let f : C(X, ℤ) :=
    ⟨(pathComponent x).indicator (fun _ => (1 : ℤ)),
      (IsClopen.pathComponent x).continuous_indicator continuous_const⟩
  have hfx : f x = 1 := by
    simp [f]
  have hfy : f y = 0 := by
    simp [f, mem_pathComponent_iff, hxy]
  have hmap :
      integralZeroChainClass (integralVertexChain (f x)) =
      integralZeroChainClass (integralVertexChain (f y)) := by
    simpa only [integralZeroChainClass_map, integralVertexChain_map] using
      congrArg (fun a => integralSingularHomologyMap 0 f a) h
  have hsingle :
      (Finsupp.single (f x) (1 : ℤ) : ℤ →₀ ℤ) =
      Finsupp.single (f y) (1 : ℤ) := by
    simpa only [integralTotallyDisconnectedZeroEquiv_vertex] using
      congrArg (fun a => integralTotallyDisconnectedZeroEquiv (X := ℤ) a) hmap
  have hcoeff := congrArg (fun c : ℤ →₀ ℤ => c 1) hsingle
  norm_num [hfx, hfy] at hcoeff

/-- This equivalence is about the original singular vertex classes and the
actual Joined relation, not a new quotient of the endpoint set. -/
theorem integralZeroVertexClass_eq_iff_joined [LocallyPathConnectedSpace X]
    {x y : X} :
    integralZeroChainClass (integralVertexChain x) =
      integralZeroChainClass (integralVertexChain y) ↔ Joined x y :=
  ⟨joined_of_integralZeroVertexClass_eq,
    integralZeroVertexClass_eq_of_joined⟩

/-- The MV difference map has zero kernel when the previous-degree
homology group of the actual covering space is trivial.

This keeps the n+1 shift explicit.  Coefficients are exactly
integralSingularCoefficients, so no coefficient replacement is involved. -/
theorem intersection_class_eq_zero_of_succ_subsingleton
    (n : ℕ) (s t : Set X)
    (hs : IsOpen s) (ht : IsOpen t)
    (hcover : ∀ x : X, x ∈ s ∨ x ∈ t)
    (hH : Subsingleton (integralSingularHomology (n + 1) X))
    (a : integralSingularHomology n (s ∩ t : Set X))
    (has : integralSingularHomologyMap n
      (ContinuousMap.inclusion (inter_subset_left : s ∩ t ⊆ s)) a = 0)
    (hat : integralSingularHomologyMap n
      (ContinuousMap.inclusion (inter_subset_right : s ∩ t ⊆ t)) a = 0) :
    a = 0 := by
  have hdiff : singularMayerVietorisDifferenceMap integralSingularCoefficients
      (TopCat.of X) s t n a = 0 := by
    change
      (integralSingularHomologyMap n
          (ContinuousMap.inclusion (inter_subset_left : s ∩ t ⊆ s)) a,
        -integralSingularHomologyMap n
          (ContinuousMap.inclusion (inter_subset_right : s ∩ t ⊆ t)) a) = (0, 0)
    simp only [has, hat, neg_zero]
  obtain ⟨b, hb⟩ :=
    (singularMayerVietoris_exact_difference integralSingularCoefficients
      (TopCat.of X) s t hs ht hcover n a).mp hdiff
  have hb0 : b = 0 := hH.elim _ _
  rw [hb0, map_zero] at hb
  exact hb.symm

/-- Homological path gluing in the intersection of two actual open sets
covering X.  The H_0 class used is the difference of the original endpoint
vertices; ordinary H_0 itself is never asserted to vanish. -/
theorem joinedIn_inter_of_open_cover_of_homologyOne_subsingleton
    [LocallyPathConnectedSpace X]
    (s t : Set X) (hs : IsOpen s) (ht : IsOpen t)
    (hcover : ∀ x : X, x ∈ s ∨ x ∈ t)
    (hH : Subsingleton (integralSingularHomology 1 X))
    {x y : X} (hxs : JoinedIn s x y) (hxt : JoinedIn t x y) :
    JoinedIn (s ∩ t) x y := by
  classical
  have hx : x ∈ s ∩ t := ⟨hxs.source_mem, hxt.source_mem⟩
  have hy : y ∈ s ∩ t := ⟨hxs.target_mem, hxt.target_mem⟩
  let x' : (s ∩ t : Set X) := ⟨x, hx⟩
  let y' : (s ∩ t : Set X) := ⟨y, hy⟩
  let a : integralSingularHomology 0 (s ∩ t : Set X) :=
    integralZeroChainClass (integralVertexChain x') -
      integralZeroChainClass (integralVertexChain y')
  have has : integralSingularHomologyMap 0
      (ContinuousMap.inclusion (inter_subset_left : s ∩ t ⊆ s)) a = 0 := by
    dsimp only [a]
    rw [map_sub, integralZeroChainClass_map, integralZeroChainClass_map,
      integralVertexChain_map, integralVertexChain_map]
    apply sub_eq_zero.mpr
    exact integralZeroVertexClass_eq_of_joined hxs.joined_subtype
  have hat : integralSingularHomologyMap 0
      (ContinuousMap.inclusion (inter_subset_right : s ∩ t ⊆ t)) a = 0 := by
    dsimp only [a]
    rw [map_sub, integralZeroChainClass_map, integralZeroChainClass_map,
      integralVertexChain_map, integralVertexChain_map]
    apply sub_eq_zero.mpr
    exact integralZeroVertexClass_eq_of_joined hxt.joined_subtype
  have ha : a = 0 :=
    intersection_class_eq_zero_of_succ_subsingleton 0 s t hs ht hcover hH a has hat
  have hvertices :
      integralZeroChainClass (integralVertexChain x') =
      integralZeroChainClass (integralVertexChain y') :=
    sub_eq_zero.mp ha
  letI : LocallyPathConnectedSpace (s ∩ t : Set X) :=
    (hs.inter ht).locallyPathConnectedSpace
  have hjoined : Joined x' y' :=
    joined_of_integralZeroVertexClass_eq hvertices
  exact (joinedIn_iff_joined hx hy).mpr hjoined

/-- Homological Phragmen--Brouwer for two disjoint actual closed sets.

Two paths are inputs, one in each complement.  The output is a newly
produced path avoiding their union.  This applies to the sphere-side
construction with X = S^3 minus an actual embedded closed square. -/
theorem joinedIn_compl_union_of_homologyOne_subsingleton
    [LocallyPathConnectedSpace X]
    (C F : Set X) (hC : IsClosed C) (hF : IsClosed F)
    (hCF : Disjoint C F)
    (hH : Subsingleton (integralSingularHomology 1 X))
    {x y : X} (hCpath : JoinedIn Cᶜ x y) (hFpath : JoinedIn Fᶜ x y) :
    JoinedIn (C ∪ F)ᶜ x y := by
  classical
  have hcover : ∀ z : X, z ∈ Cᶜ ∨ z ∈ Fᶜ := by
    intro z
    by_cases hz : z ∈ C
    · exact Or.inr (fun hzf => (Set.disjoint_left.mp hCF) hz hzf)
    · exact Or.inl hz
  have hjoined := joinedIn_inter_of_open_cover_of_homologyOne_subsingleton
    Cᶜ Fᶜ hC.isOpen_compl hF.isOpen_compl hcover hH hCpath hFpath
  simpa only [compl_union] using hjoined

end RauzyN4.BingHomologicalPB
