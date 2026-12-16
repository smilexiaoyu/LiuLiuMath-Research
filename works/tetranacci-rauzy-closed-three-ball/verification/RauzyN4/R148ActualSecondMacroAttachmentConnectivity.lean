import RauzyN4.R148ActualSecondMacroTreeWitness
import RauzyN4.R148ActualSecondMacroPredecessorFiltering
import RauzyN4.R148ActualSecondMacroCompleteContactAtlas
import RauzyN4.R148SecondReturnCarrierModels
import RauzyN4.BalancedContacts
import RauzyN4.RootLocalPaths
import RauzyN4.R148AffineRootMemberBoundary
import Mathlib.Tactic

/-!
Actual complete attachment connectivity.

The complete actual second-predecessor attachment is consumed as the union of
the sixteen nonempty entries of the `Fin 2 × Fin 12` whole-contact atlas.  Each
entry is given a genuine path-connected whole carrier.  The fifteen joining
edges are consumed from `R148ActualSecondMacroTreeWitness`, whose theorem
contains an actual common stable-plane point for both endpoint carriers.  Thus
the graph is only an indexing device: no finite graph edge is used as a
geometric premise.

This file intentionally does not state an open-cut, loop-filling, or all-q
transport result.  It is a closed whole-atlas connectivity consumer only.
-/

noncomputable section
open Set Topology
open scoped Classical

namespace RauzyN4.R148ActualSecondMacroAttachmentConnectivity

open OriginalStopping AffineCylinderInteriors
open R148ActualSecondMacroLiteralCells
open R148ActualSecondMacroWholePredecessorContacts
open R148ActualSecondMacroFirstCrossContacts
open R148ActualSecondMacroSecondCrossContacts
open R148ActualSecondMacroCompleteContactAtlas
open R148ActualSecondMacroPredecessorFiltering
open R148SecondReturnCarrierModels
open R148FullReturnContactNormalization
open R148ActualSecondMacroTreeWitness

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

private theorem nonempty_subsingleton_isPathConnected {S : Set stablePlane}
    (hS : S.Nonempty)
    (hsub : ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → x = y) :
    IsPathConnected S := by
  obtain ⟨x, hx⟩ := hS
  refine ⟨x, hx, ?_⟩
  intro y hy
  rw [hsub hy hx]
  exact JoinedIn.refl hx

private theorem planeRoot_isPathConnected (r : Fin 12) :
    IsPathConnected (planeRoot r) :=
  (rootContact_isPathConnected r).preimage_coe
    (R148AffineRootMemberBoundary.rootContact_subset_plane r)

private theorem root_image_isPathConnected
    (b : OriginalStopping.Blocks) (r : Fin 12) :
    IsPathConnected (wordHomeomorph (word b) '' planeRoot r) :=
  (planeRoot_isPathConnected r).image (wordHomeomorph (word b)).continuous

private theorem balanced_carrier_isPathConnected (q : Z4)
    (hq : q ∈ sixBalanced) :
    IsPathConnected (secondBalancedPointCarrier q) := by
  apply nonempty_subsingleton_isPathConnected
  · let z : stablePlane :=
      ⟨balancedPoint q, originalTile_subset_plane (balancedPoint_mem hq).1⟩
    refine ⟨z, ?_⟩
    change (z : R4) ∈ ({balancedPoint q} : Set R4)
    simp [z]
  · intro x hx y hy
    apply Subtype.ext
    change (x : R4) ∈ ({balancedPoint q} : Set R4) at hx
    change (y : R4) ∈ ({balancedPoint q} : Set R4) at hy
    exact (mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hy).symm

private theorem balanced_image_isPathConnected
    (b : OriginalStopping.Blocks) (q : Z4) (hq : q ∈ sixBalanced) :
    IsPathConnected
      (wordHomeomorph (word b) '' secondBalancedPointCarrier q) :=
  (balanced_carrier_isPathConnected q hq).image
    (wordHomeomorph (word b)).continuous

private theorem return21_zero_image_isPathConnected
    (b : OriginalStopping.Blocks) :
    IsPathConnected (wordHomeomorph (word b) '' returnOverlap 21 0) :=
  return21_zero_isPathConnected.image (wordHomeomorph (word b)).continuous

private theorem return21_one_image_isPathConnected
    (b : OriginalStopping.Blocks) :
    IsPathConnected (wordHomeomorph (word b) '' returnOverlap 21 1) :=
  return21_one_isPathConnected.image (wordHomeomorph (word b)).continuous

private theorem return24_zero_image_isPathConnected
    (b : OriginalStopping.Blocks) :
    IsPathConnected (wordHomeomorph (word b) '' returnOverlap 24 0) :=
  return24_zero_isPathConnected.image (wordHomeomorph (word b)).continuous

private theorem return24_one_image_isPathConnected
    (b : OriginalStopping.Blocks) :
    IsPathConnected (wordHomeomorph (word b) '' returnOverlap 24 1) :=
  return24_one_isPathConnected.image (wordHomeomorph (word b)).continuous

private theorem return31_zero_image_isPathConnected
    (b : OriginalStopping.Blocks) :
    IsPathConnected (wordHomeomorph (word b) '' returnOverlap 31 0) :=
  return31_zero_isPathConnected.image (wordHomeomorph (word b)).continuous

private theorem return36_zero_image_isPathConnected
    (b : OriginalStopping.Blocks) :
    IsPathConnected (wordHomeomorph (word b) '' returnOverlap 36 0) :=
  return36_zero_isPathConnected.image (wordHomeomorph (word b)).continuous

/-- The sixteen whole atlas entries which are not empty. -/
def secondActivePair : Fin 16 → Fin 2 × Fin 12 :=
  ![
    (0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),
    (0,8),(0,9),(0,11),(1,2),(1,8),(1,9),(1,10),(1,11)
  ]

def secondActivePiece (j : Fin 16) : Set stablePlane :=
  secondCrossModel (secondActivePair j).1 (secondActivePair j).2

private theorem second_active_piece_isPathConnected (j : Fin 16) :
    IsPathConnected (secondActivePiece j) := by
  fin_cases j
  · change IsPathConnected
      (wordHomeomorph (word (secondOldCell 0)) '' planeRoot 9)
    exact root_image_isPathConnected (secondOldCell 0) 9
  · change IsPathConnected
      (wordHomeomorph (word (secondOldCell 1)) ''
        secondBalancedPointCarrier (Coloured.Kernel.carryVector 27))
    exact balanced_image_isPathConnected (secondOldCell 1)
      (Coloured.Kernel.carryVector 27) (by decide)
  · change IsPathConnected
      (wordHomeomorph (word (secondOldCell 2)) '' planeRoot 5)
    exact root_image_isPathConnected (secondOldCell 2) 5
  · change IsPathConnected
      (wordHomeomorph (word secondMacroNew0) '' returnOverlap 21 0)
    exact return21_zero_image_isPathConnected secondMacroNew0
  · change IsPathConnected
      (wordHomeomorph (word secondMacroNew0) '' returnOverlap 21 1)
    exact return21_one_image_isPathConnected secondMacroNew0
  · change IsPathConnected
      (wordHomeomorph (word (secondOldCell 5)) '' planeRoot 4)
    exact root_image_isPathConnected (secondOldCell 5) 4
  · change IsPathConnected
      (wordHomeomorph (word secondMacroNew0) '' returnOverlap 24 0)
    exact return24_zero_image_isPathConnected secondMacroNew0
  · change IsPathConnected
      (wordHomeomorph (word secondMacroNew0) '' returnOverlap 24 1)
    exact return24_one_image_isPathConnected secondMacroNew0
  · change IsPathConnected
      (wordHomeomorph (word (secondOldCell 8)) ''
        secondBalancedPointCarrier (Coloured.Kernel.carryVector 6))
    exact balanced_image_isPathConnected (secondOldCell 8)
      (Coloured.Kernel.carryVector 6) (by decide)
  · change IsPathConnected
      (wordHomeomorph (word secondMacroNew0) '' returnOverlap 31 0)
    exact return31_zero_image_isPathConnected secondMacroNew0
  · change IsPathConnected
      (wordHomeomorph (word (secondOldCell 11)) '' planeRoot 1)
    exact root_image_isPathConnected (secondOldCell 11) 1
  · change IsPathConnected
      (wordHomeomorph (word (secondCutCell 3)) ''
        secondBalancedPointCarrier (Coloured.Kernel.carryVector 27))
    exact balanced_image_isPathConnected (secondCutCell 3)
      (Coloured.Kernel.carryVector 27) (by decide)
  · change IsPathConnected
      (wordHomeomorph (word (secondCutCell 10)) '' planeRoot 5)
    exact root_image_isPathConnected (secondCutCell 10) 5
  · change IsPathConnected
      (wordHomeomorph (word secondMacroNew1) '' returnOverlap 21 0)
    exact return21_zero_image_isPathConnected secondMacroNew1
  · change IsPathConnected
      (wordHomeomorph (word secondMacroNew1) '' returnOverlap 36 0)
    exact return36_zero_image_isPathConnected secondMacroNew1
  · change IsPathConnected
      (wordHomeomorph (word (secondCutCell 13)) '' planeRoot 4)
    exact root_image_isPathConnected (secondCutCell 13) 4

/-- Parent/child slots, in the actual fifteen-edge tree order. -/
def secondTreeEdge : Fin 15 → Fin 16 × Fin 16 :=
  ![
    (0,1),(0,2),(0,3),(0,5),(0,6),(0,7),
    (2,8),(2,9),(2,4),(2,11),(5,10),(8,12),(9,13),(10,15),(15,14)
  ]

private theorem second_tree_edge_nonempty (e : Fin 15) :
    (secondActivePiece (secondTreeEdge e).1 ∩
      secondActivePiece (secondTreeEdge e).2).Nonempty := by
  have h := second_tree_actual_cross_piece_intersections_nonempty e
  fin_cases e <;>
    simpa [secondActivePiece, secondActivePair, secondTreeEdge,
      secondTreeParent, secondTreeChild] using h

private def secondTree0 : Set stablePlane := secondActivePiece 0
private def secondTree1 : Set stablePlane := secondTree0 ∪ secondActivePiece 1
private def secondTree2 : Set stablePlane := secondTree1 ∪ secondActivePiece 2
private def secondTree3 : Set stablePlane := secondTree2 ∪ secondActivePiece 3
private def secondTree4 : Set stablePlane := secondTree3 ∪ secondActivePiece 5
private def secondTree5 : Set stablePlane := secondTree4 ∪ secondActivePiece 6
private def secondTree6 : Set stablePlane := secondTree5 ∪ secondActivePiece 7
private def secondTree7 : Set stablePlane := secondTree6 ∪ secondActivePiece 8
private def secondTree8 : Set stablePlane := secondTree7 ∪ secondActivePiece 9
private def secondTree9 : Set stablePlane := secondTree8 ∪ secondActivePiece 4
private def secondTree10 : Set stablePlane := secondTree9 ∪ secondActivePiece 11
private def secondTree11 : Set stablePlane := secondTree10 ∪ secondActivePiece 10
private def secondTree12 : Set stablePlane := secondTree11 ∪ secondActivePiece 12
private def secondTree13 : Set stablePlane := secondTree12 ∪ secondActivePiece 13
private def secondTree14 : Set stablePlane := secondTree13 ∪ secondActivePiece 15
private def secondTree15 : Set stablePlane := secondTree14 ∪ secondActivePiece 14

def secondTreeUnion : Set stablePlane := secondTree15

private theorem second_tree_union_isPathConnected :
    IsPathConnected secondTreeUnion := by
  have h0 : IsPathConnected secondTree0 := by
    exact second_active_piece_isPathConnected 0
  have h01 : (secondTree0 ∩ secondActivePiece 1).Nonempty := by
    simpa [secondTree0, secondTreeEdge] using second_tree_edge_nonempty 0
  have h1 : IsPathConnected secondTree1 :=
    h0.union (second_active_piece_isPathConnected 1) h01

  have h02 : (secondTree1 ∩ secondActivePiece 2).Nonempty := by
    rcases second_tree_edge_nonempty 1 with ⟨x, hx, hy⟩
    change x ∈ secondActivePiece 0 at hx
    change x ∈ secondActivePiece 2 at hy
    refine ⟨x, ?_, hy⟩
    exact (Or.inl hx)
  have h2 : IsPathConnected secondTree2 :=
    h1.union (second_active_piece_isPathConnected 2) h02

  have h03 : (secondTree2 ∩ secondActivePiece 3).Nonempty := by
    rcases second_tree_edge_nonempty 2 with ⟨x, hx, hy⟩
    change x ∈ secondActivePiece 0 at hx
    change x ∈ secondActivePiece 3 at hy
    refine ⟨x, ?_, hy⟩
    exact (Or.inl (Or.inl hx))
  have h3 : IsPathConnected secondTree3 :=
    h2.union (second_active_piece_isPathConnected 3) h03

  have h05 : (secondTree3 ∩ secondActivePiece 5).Nonempty := by
    rcases second_tree_edge_nonempty 3 with ⟨x, hx, hy⟩
    change x ∈ secondActivePiece 0 at hx
    change x ∈ secondActivePiece 5 at hy
    refine ⟨x, ?_, hy⟩
    exact (Or.inl (Or.inl (Or.inl hx)))
  have h4 : IsPathConnected secondTree4 :=
    h3.union (second_active_piece_isPathConnected 5) h05

  have h06 : (secondTree4 ∩ secondActivePiece 6).Nonempty := by
    rcases second_tree_edge_nonempty 4 with ⟨x, hx, hy⟩
    change x ∈ secondActivePiece 0 at hx
    change x ∈ secondActivePiece 6 at hy
    refine ⟨x, ?_, hy⟩
    exact (Or.inl (Or.inl (Or.inl (Or.inl hx))))
  have h5 : IsPathConnected secondTree5 :=
    h4.union (second_active_piece_isPathConnected 6) h06

  have h07 : (secondTree5 ∩ secondActivePiece 7).Nonempty := by
    rcases second_tree_edge_nonempty 5 with ⟨x, hx, hy⟩
    change x ∈ secondActivePiece 0 at hx
    change x ∈ secondActivePiece 7 at hy
    refine ⟨x, ?_, hy⟩
    exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx)))))
  have h6 : IsPathConnected secondTree6 :=
    h5.union (second_active_piece_isPathConnected 7) h07

  have h08 : (secondTree6 ∩ secondActivePiece 8).Nonempty := by
    rcases second_tree_edge_nonempty 6 with ⟨x, hx, hy⟩
    change x ∈ secondActivePiece 2 at hx
    change x ∈ secondActivePiece 8 at hy
    refine ⟨x, ?_, hy⟩
    exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx)))))
  have h7 : IsPathConnected secondTree7 :=
    h6.union (second_active_piece_isPathConnected 8) h08

  have h09 : (secondTree7 ∩ secondActivePiece 9).Nonempty := by
    rcases second_tree_edge_nonempty 7 with ⟨x, hx, hy⟩
    change x ∈ secondActivePiece 2 at hx
    change x ∈ secondActivePiece 9 at hy
    refine ⟨x, ?_, hy⟩
    exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))))
  have h8 : IsPathConnected secondTree8 :=
    h7.union (second_active_piece_isPathConnected 9) h09

  have h04 : (secondTree8 ∩ secondActivePiece 4).Nonempty := by
    rcases second_tree_edge_nonempty 8 with ⟨x, hx, hy⟩
    change x ∈ secondActivePiece 2 at hx
    change x ∈ secondActivePiece 4 at hy
    refine ⟨x, ?_, hy⟩
    exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx)))))))
  have h9 : IsPathConnected secondTree9 :=
    h8.union (second_active_piece_isPathConnected 4) h04

  have h011 : (secondTree9 ∩ secondActivePiece 11).Nonempty := by
    rcases second_tree_edge_nonempty 9 with ⟨x, hx, hy⟩
    change x ∈ secondActivePiece 2 at hx
    change x ∈ secondActivePiece 11 at hy
    refine ⟨x, ?_, hy⟩
    exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))))))
  have h10 : IsPathConnected secondTree10 :=
    h9.union (second_active_piece_isPathConnected 11) h011

  have h010 : (secondTree10 ∩ secondActivePiece 10).Nonempty := by
    rcases second_tree_edge_nonempty 10 with ⟨x, hx, hy⟩
    change x ∈ secondActivePiece 5 at hx
    change x ∈ secondActivePiece 10 at hy
    refine ⟨x, ?_, hy⟩
    exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx)))))))
  have h11 : IsPathConnected secondTree11 :=
    h10.union (second_active_piece_isPathConnected 10) h010

  have h18 : (secondTree11 ∩ secondActivePiece 12).Nonempty := by
    rcases second_tree_edge_nonempty 11 with ⟨x, hx, hy⟩
    change x ∈ secondActivePiece 8 at hx
    change x ∈ secondActivePiece 12 at hy
    refine ⟨x, ?_, hy⟩
    exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx)))))
  have h12 : IsPathConnected secondTree12 :=
    h11.union (second_active_piece_isPathConnected 12) h18

  have h19 : (secondTree12 ∩ secondActivePiece 13).Nonempty := by
    rcases second_tree_edge_nonempty 12 with ⟨x, hx, hy⟩
    change x ∈ secondActivePiece 9 at hx
    change x ∈ secondActivePiece 13 at hy
    refine ⟨x, ?_, hy⟩
    exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx)))))
  have h13 : IsPathConnected secondTree13 :=
    h12.union (second_active_piece_isPathConnected 13) h19

  have h1B : (secondTree13 ∩ secondActivePiece 15).Nonempty := by
    rcases second_tree_edge_nonempty 13 with ⟨x, hx, hy⟩
    change x ∈ secondActivePiece 10 at hx
    change x ∈ secondActivePiece 15 at hy
    refine ⟨x, ?_, hy⟩
    exact (Or.inl (Or.inl (Or.inr hx)))
  have h14 : IsPathConnected secondTree14 :=
    h13.union (second_active_piece_isPathConnected 15) h1B

  have h1A : (secondTree14 ∩ secondActivePiece 14).Nonempty := by
    rcases second_tree_edge_nonempty 14 with ⟨x, hx, hy⟩
    change x ∈ secondActivePiece 15 at hx
    change x ∈ secondActivePiece 14 at hy
    refine ⟨x, ?_, hy⟩
    exact (Or.inr hx)
  simpa [secondTreeUnion, secondTree15] using
    h14.union (second_active_piece_isPathConnected 14) h1A

private theorem second_active_piece_subset_tree (j : Fin 16) :
    secondActivePiece j ⊆ secondTreeUnion := by
  intro x hx
  fin_cases j
  · exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx)))))))))))))))
  · exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx)))))))))))))))
  · exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))))))))))))
  · exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx)))))))))))))
  · exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx)))))))
  · exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))))))))))
  · exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx)))))))))))
  · exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))))))))
  · exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx)))))))))
  · exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))))))
  · exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx)))))
  · exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))))
  · exact (Or.inl (Or.inl (Or.inl (Or.inr hx))))
  · exact (Or.inl (Or.inl (Or.inr hx)))
  · exact (Or.inr hx)
  · exact (Or.inl (Or.inr hx))

private theorem second_active_piece_subset_atlas (j : Fin 16) :
    secondActivePiece j ⊆ ⋃ i : Fin 2, ⋃ k : Fin 12, secondCrossModel i k := by
  intro x hx
  refine mem_iUnion.mpr ⟨(secondActivePair j).1, ?_⟩
  exact mem_iUnion.mpr ⟨(secondActivePair j).2, hx⟩

private theorem second_atlas_piece_subset_tree (i : Fin 2) (k : Fin 12) :
    secondCrossModel i k ⊆ secondTreeUnion := by
  fin_cases i <;> fin_cases k
  · exact second_active_piece_subset_tree 0
  · exact second_active_piece_subset_tree 1
  · exact second_active_piece_subset_tree 2
  · exact second_active_piece_subset_tree 3
  · exact second_active_piece_subset_tree 4
  · exact second_active_piece_subset_tree 5
  · exact second_active_piece_subset_tree 6
  · exact second_active_piece_subset_tree 7
  · exact second_active_piece_subset_tree 8
  · exact second_active_piece_subset_tree 9
  · simp [secondCrossModel, secondNew0OldModel]
  · exact second_active_piece_subset_tree 10
  · simp [secondCrossModel, secondNew1OldModel]
  · simp [secondCrossModel, secondNew1OldModel]
  · exact second_active_piece_subset_tree 11
  · simp [secondCrossModel, secondNew1OldModel]
  · simp [secondCrossModel, secondNew1OldModel]
  · simp [secondCrossModel, secondNew1OldModel]
  · simp [secondCrossModel, secondNew1OldModel]
  · simp [secondCrossModel, secondNew1OldModel]
  · exact second_active_piece_subset_tree 12
  · exact second_active_piece_subset_tree 13
  · exact second_active_piece_subset_tree 14
  · exact second_active_piece_subset_tree 15

private theorem second_tree_union_subset_atlas :
    secondTreeUnion ⊆ ⋃ i : Fin 2, ⋃ k : Fin 12, secondCrossModel i k := by
  have h0 := second_active_piece_subset_atlas 0
  have h1 := union_subset h0 (second_active_piece_subset_atlas 1)
  have h2 := union_subset h1 (second_active_piece_subset_atlas 2)
  have h3 := union_subset h2 (second_active_piece_subset_atlas 3)
  have h4 := union_subset h3 (second_active_piece_subset_atlas 5)
  have h5 := union_subset h4 (second_active_piece_subset_atlas 6)
  have h6 := union_subset h5 (second_active_piece_subset_atlas 7)
  have h7 := union_subset h6 (second_active_piece_subset_atlas 8)
  have h8 := union_subset h7 (second_active_piece_subset_atlas 9)
  have h9 := union_subset h8 (second_active_piece_subset_atlas 4)
  have h10 := union_subset h9 (second_active_piece_subset_atlas 11)
  have h11 := union_subset h10 (second_active_piece_subset_atlas 10)
  have h12 := union_subset h11 (second_active_piece_subset_atlas 12)
  have h13 := union_subset h12 (second_active_piece_subset_atlas 13)
  have h14 := union_subset h13 (second_active_piece_subset_atlas 15)
  exact union_subset h14 (second_active_piece_subset_atlas 14)

private theorem second_tree_union_eq_complete_contact_atlas :
    secondTreeUnion = ⋃ i : Fin 2, ⋃ k : Fin 12, secondCrossModel i k := by
  apply Subset.antisymm
  · exact second_tree_union_subset_atlas
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hi
    exact second_atlas_piece_subset_tree i k hk

/-- The actual predicate attachment is path connected as a closed whole atlas. -/
theorem actual_second_predecessor_attachment_isPathConnected :
    IsPathConnected actualSecondPredecessorAttachment := by
  rw [actual_full_predecessor_attachment_eq_complete_contact_atlas,
    ← second_tree_union_eq_complete_contact_atlas]
  exact second_tree_union_isPathConnected

end RauzyN4.R148ActualSecondMacroAttachmentConnectivity
