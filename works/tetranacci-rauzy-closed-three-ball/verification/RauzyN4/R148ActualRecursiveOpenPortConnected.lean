import RauzyN4.R148ActualRecursivePortEndpointNeighborhoods
import RauzyN4.R148ActualRecursiveOpenPortPieceContractions

/-!
Recovery of the actual recursive open port's whole-point path argument.
The original RetainedAnchors draft contains this argument after a large
unverified address machine. Here the already checked complete endpoint star,
whole same-level arcs, and whole disk cuts supply the needed geometry.

Every point, every forward level, and all retained rim aliases are included.
The point X really belongs to D1 and g(D1), and its whole selected star lies
in the SAME original open pair union. No inverse invariance, finite path
subdivision, graph-to-pi1 inference, open-side filling, or ball is asserted.
-/

noncomputable section
open Set Topology
open scoped Classical

namespace RauzyN4.R148ActualRecursiveOpenPortConnected
open ReversingZipper OriginalStopping AffineCylinderInteriors
open R148ActualRecursivePortAffine R148ActualRecursivePortInvariance
open R148ActualRecursivePortDecomposition R148ActualRecursivePortIntersections
open R148ActualRecursiveOpenPortGeometry R148ActualRecursiveOpenDiskPorts
open R148ActualRecursivePortArcRetentions
open R148ActualRecursivePortEndpointNeighborhoods
open R148ActualRecursiveOpenPortPieceContractions

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 20000

local notation "PortG" => RauzyN4.R148ActualRecursivePortAffine.G

/-- The short exact point identity already written in the old recovery
draft. Its bank membership retains the entire complete stopping cell. -/
theorem b00Point_eq_next_D1_frame :
    b00Point = wordHomeomorph (word (aBlocks ++ [0, 1])) (kernelPoint 18) := by
  apply Subtype.ext
  change RauzyN4.affineWord (word (bBlocks ++ [0, 0]))
    (Coloured.Kernel.witnessPoint 23) =
      RauzyN4.affineWord (word (aBlocks ++ [0, 1])) (Coloured.Kernel.witnessPoint 18)
  unfold Coloured.Kernel.witnessPoint
  rw [affineWord_rationalPoint, affineWord_rationalPoint]
  congr 1
  decide

theorem whole_g_D1_image :
    g '' D1 = planeCell (aBlocks ++ [0, 1]) ∩ planeCell (bBlocks ++ [3]) := by
  change g '' (cellA [] ∩ cellB [0, 1]) = _
  rw [image_inter g.injective, g_image_cellA, g_image_cellB]
  change planeCell (bBlocks ++ [3]) ∩ planeCell (aBlocks ++ [0, 1]) = _
  exact Set.inter_comm _ _

theorem b00Point_mem_g_D1 : b00Point ∈ g '' D1 := by
  rw [whole_g_D1_image]
  constructor
  · rw [b00Point_eq_next_D1_frame]
    exact kernelPoint_image_mem (aBlocks ++ [0, 1]) 18
  · rw [b00Point_eq_B1110_image]
    exact kernelPoint_image_mem (bBlocks ++ [3]) 15

theorem actual_X_interlevel_bridge : b00Point ∈ (D1 ∩ g '' D1) ∩ PortG :=
  ⟨⟨b00Point_mem_D1, b00Point_mem_g_D1⟩, b00Point_mem_G⟩

theorem iterated_X_mem_own_D1 (j : ℕ) : (g^[j]) b00Point ∈ actualCut j 0 :=
  ⟨⟨b00Point, b00Point_mem_D1, rfl⟩,
    iterate_image_open_port_subset j ⟨b00Point, b00Point_mem_G, rfl⟩⟩

theorem iterated_X_mem_next_D1 (j : ℕ) : (g^[j]) b00Point ∈ actualCut (j + 1) 0 := by
  obtain ⟨z, hz, he⟩ := b00Point_mem_g_D1
  refine ⟨⟨z, hz, ?_⟩,
    iterate_image_open_port_subset j ⟨b00Point, b00Point_mem_G, rfl⟩⟩
  change (g^[j + 1]) z = (g^[j]) b00Point
  rw [Function.iterate_succ_apply, he]

def levelCluster (j : ℕ) : Set stablePlane :=
  ((actualCut j 0 ∪ actualCut j 1) ∪ actualCut j 2) ∪ actualCut j 3

theorem actualCut_subset_levelCluster (j : ℕ) (i : Fin 4) :
    actualCut j i ⊆ levelCluster j := by
  fin_cases i
  · exact fun _ h => Or.inl (Or.inl (Or.inl h))
  · exact fun _ h => Or.inl (Or.inl (Or.inr h))
  · exact fun _ h => Or.inl (Or.inr h)
  · exact fun _ h => Or.inr h

theorem levelCluster_subset_open_port (j : ℕ) : levelCluster j ⊆ PortG := by
  intro x hx
  rcases hx with ((hx | hx) | hx) | hx <;> exact hx.2

/-- Nonemptiness here comes from a proved COMPLETE actual open arc,
not from a chosen graph edge or a finite sample of its parameter. -/
theorem actual_same_level_join_01 (j : ℕ) :
    (actualCut j 0 ∩ actualCut j 1).Nonempty := by
  obtain ⟨x, hx⟩ := (iterated_D1_D2_open_cut_isPathConnected j).nonempty
  exact ⟨x,
    ⟨⟨Set.image_mono Set.inter_subset_left hx.1, hx.2⟩,
      ⟨Set.image_mono Set.inter_subset_right hx.1, hx.2⟩⟩⟩

theorem actual_same_level_join_12 (j : ℕ) :
    (actualCut j 1 ∩ actualCut j 2).Nonempty := by
  obtain ⟨x, hx⟩ := (iterated_D2_D3_open_cut_isPathConnected j).nonempty
  exact ⟨x,
    ⟨⟨Set.image_mono Set.inter_subset_left hx.1, hx.2⟩,
      ⟨Set.image_mono Set.inter_subset_right hx.1, hx.2⟩⟩⟩

theorem actual_same_level_join_03 (j : ℕ) :
    (actualCut j 0 ∩ actualCut j 3).Nonempty := by
  obtain ⟨x, hx⟩ := (iterated_D1_D4_open_cut_isPathConnected j).nonempty
  exact ⟨x,
    ⟨⟨Set.image_mono Set.inter_subset_left hx.1, hx.2⟩,
      ⟨Set.image_mono Set.inter_subset_right hx.1, hx.2⟩⟩⟩

theorem actual_levelCluster_isPathConnected (j : ℕ) : IsPathConnected (levelCluster j) := by
  have h (i : Fin 4) : IsPathConnected (actualCut j i) :=
    iterated_open_piece_isPathConnected j i
  have h01 := (h 0).union (h 1) (actual_same_level_join_01 j)
  have h012 : IsPathConnected ((actualCut j 0 ∪ actualCut j 1) ∪ actualCut j 2) := by
    apply h01.union (h 2)
    obtain ⟨x, hx⟩ := actual_same_level_join_12 j
    exact ⟨x, Or.inr hx.1, hx.2⟩
  apply h012.union (h 3)
  obtain ⟨x, hx⟩ := actual_same_level_join_03 j
  exact ⟨x, Or.inl (Or.inl hx.1), hx.2⟩

/-- All members at one level reach its SAME original anchor using actual
paths within the entire level cluster. Retained rim points are included. -/
theorem point_in_piece_joined_level_X (j : ℕ) (i : Fin 4) (x : stablePlane)
    (hx : x ∈ actualCut j i) : JoinedIn PortG x ((g^[j]) b00Point) :=
  ((actual_levelCluster_isPathConnected j).joinedIn _
    (actualCut_subset_levelCluster j i hx) _
    (actualCut_subset_levelCluster j 0 (iterated_X_mem_own_D1 j))).mono
      (levelCluster_subset_open_port j)

theorem level_X_joined_initial_X (j : ℕ) :
    JoinedIn PortG ((g^[j]) b00Point) b00Point := by
  induction j with
  | zero => exact JoinedIn.refl b00Point_mem_G
  | succ j ih =>
      have hs : JoinedIn PortG ((g^[j + 1]) b00Point) ((g^[j]) b00Point) :=
        (iterated_open_piece_joined (j + 1) 0 _ _
          (iterated_X_mem_own_D1 (j + 1)) (iterated_X_mem_next_D1 j)).mono
          (fun _ h => h.2)
      exact hs.trans ih

/-- DJ's complete cover handles every non-exit point and every alias.
The finite number of path concatenations is obtained only AFTER locating
the point's actual carrier. No arbitrary path is subdivided here. -/
theorem actual_open_port_joined_b00Point (x : stablePlane) (hx : x ∈ PortG) :
    JoinedIn PortG x b00Point := by
  have hcover : (⟨x, hx⟩ : ↥PortG) ∈ ⋃ a : ℕ × Fin 4, openPortPieceFamily a := by
    rw [open_port_piece_family_cover]
    exact Set.mem_univ _
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hcover
  have hpiece : x ∈ actualCut a.1 a.2 := ⟨ha, hx⟩
  exact (point_in_piece_joined_level_X a.1 a.2 x hpiece).trans
    (level_X_joined_initial_X a.1)

theorem actual_open_port_all_points_joined (x y : stablePlane)
    (hx : x ∈ PortG) (hy : y ∈ PortG) : JoinedIn PortG x y :=
  (actual_open_port_joined_b00Point x hx).trans
    (actual_open_port_joined_b00Point y hy).symm

theorem actual_open_port_isPathConnected : IsPathConnected PortG := by
  rw [isPathConnected_iff]
  exact ⟨⟨b00Point, b00Point_mem_G⟩,
    fun x hx y hy => actual_open_port_all_points_joined x y hx hy⟩

theorem actual_open_port_pathConnectedSpace : PathConnectedSpace ↥PortG :=
  isPathConnected_iff_pathConnectedSpace.mp actual_open_port_isPathConnected

theorem actual_open_port_whole_paths (x y : stablePlane)
    (hx : x ∈ PortG) (hy : y ∈ PortG) :
    ∃ γ : Path x y, ∀ t, γ t ∈ PortG :=
  actual_open_port_all_points_joined x y hx hy

end RauzyN4.R148ActualRecursiveOpenPortConnected
