import RauzyN4.R148ActualRecursiveOpenPortConnected
import RauzyN4.R148ActualRecursiveOpenPortPieceContractions

/-!
Actual relative density for the recursive open port.

The whole root disk model supplies a dense intrinsic open disk, and the DM
inclusion of that disk into the literal cut supplies density in every whole
iterated carrier.  The fixed point is captured by the actual iterates of
`b00Point`; the contraction estimate then gives the only limit point not
covered by a fixed finite level.  No inverse invariance or `F` local
path-connectedness is asserted here.
-/

noncomputable section
open Set Topology
open scoped Classical

namespace RauzyN4.R148ActualRecursiveOpenPortDensity
open ReversingZipper
open R148ActualRecursivePortAffine R148ActualRecursivePortInvariance
open R148ActualRecursivePortDecomposition
open R148ActualRecursivePortRootIdentifications
open R148ActualRecursiveOpenPortGeometry
open R148ActualRecursiveOpenPortPieceContractions
open R148ActualRecursiveOpenDiskPorts
open R148ActualRecursiveOpenPortConnected
open R148RootBoundaryPunctureHomology

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000

local notation "PortG" => RauzyN4.R148ActualRecursivePortAffine.G

theorem actualCut_dense_in_wholePieceCarrier (j : ℕ) (i : Fin 4) :
    Dense (Subtype.val ⁻¹' actualCut j i : Set ↥(wholePieceCarrier j i)) := by
  let H := (boundaryFixedModel (pieceRoot i)).homeomorph
  let E := wholeDiskPieceHomeomorph j i
  have hmodel_image : H '' rootIntrinsicInterior (pieceRoot i) = modelOpenDisk := by
    ext u
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (boundaryFixedModel_mem_ball_iff (pieceRoot i) x).mpr hx
    · intro hu
      obtain ⟨x, rfl⟩ := H.surjective u
      exact ⟨x, (boundaryFixedModel_mem_ball_iff (pieceRoot i) x).mp hu, rfl⟩
  have hmodel_closure :
      closure modelOpenDisk = (Set.univ : Set ↥ModelDisk) := by
    calc
      closure modelOpenDisk = closure (H '' rootIntrinsicInterior (pieceRoot i)) := by
        rw [hmodel_image]
      _ = H '' closure (rootIntrinsicInterior (pieceRoot i)) :=
        (H.image_closure _).symm
      _ = H '' (Set.univ : Set ↥(rootContact (pieceRoot i))) := by
        rw [rootIntrinsicInterior_closure]
      _ = Set.univ := by
        apply Set.eq_univ_iff_forall.mpr
        intro u
        exact ⟨H.symm u, Set.mem_univ _, H.apply_symm_apply u⟩
  have hopen :
      E '' modelOpenDisk ⊆
        (Subtype.val ⁻¹' actualCut j i : Set ↥(wholePieceCarrier j i)) := by
    rintro y ⟨u, hu, rfl⟩
    change (E u : stablePlane) ∈ actualCut j i
    refine ⟨(E u).property, ?_⟩
    exact modelOpenDisk_subset_cutDiskDomain j i hu
  have himage_dense :
      closure (E '' modelOpenDisk) = (Set.univ : Set ↥(wholePieceCarrier j i)) := by
    calc
      closure (E '' modelOpenDisk) = E '' closure modelOpenDisk :=
        (E.image_closure _).symm
      _ = E '' (Set.univ : Set ↥ModelDisk) := by rw [hmodel_closure]
      _ = Set.univ := by
        apply Set.eq_univ_iff_forall.mpr
        intro y
        exact ⟨E.symm y, Set.mem_univ _, E.apply_symm_apply y⟩
  rw [dense_iff_closure_eq]
  apply Set.eq_univ_iff_forall.mpr
  intro y
  have hy : y ∈ closure (E '' modelOpenDisk) := by
    rw [himage_dense]
    exact Set.mem_univ _
  exact closure_mono hopen hy

private theorem wholePieceCarrier_subset_closure_open_port (j : ℕ) (i : Fin 4) :
    wholePieceCarrier j i ⊆ closure PortG := by
  intro x hx
  let y : ↥(wholePieceCarrier j i) := ⟨x, hx⟩
  have hy :
      y ∈ closure (Subtype.val ⁻¹' actualCut j i : Set ↥(wholePieceCarrier j i)) := by
    rw [(actualCut_dense_in_wholePieceCarrier j i).closure_eq]
    exact Set.mem_univ _
  have himage :
      (Subtype.val : ↥(wholePieceCarrier j i) → stablePlane) ''
          (Subtype.val ⁻¹' actualCut j i : Set ↥(wholePieceCarrier j i)) =
        actualCut j i := by
    apply Set.Subset.antisymm
    · rintro z ⟨w, hw, rfl⟩
      exact hw
    · intro z hz
      exact ⟨⟨z, hz.1⟩, hz, rfl⟩
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image] at hy
  rw [himage] at hy
  change x ∈ closure (actualCut j i) at hy
  exact closure_mono (fun _ hz => hz.2) hy

theorem fixedPoint_mem_closure_open_port : fixedPoint ∈ closure PortG := by
  rw [mem_closure_iff]
  intro U hU hfixed
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hfixed)
  obtain ⟨N, hN⟩ := eventual_whole_F_capture ε hε
  let j : ℕ := N
  let y : stablePlane := (g^[j]) b00Point
  have hyCut : y ∈ actualCut j 0 :=
    R148ActualRecursiveOpenPortConnected.iterated_X_mem_own_D1 j
  have hyPort : y ∈ PortG := hyCut.2
  have hbF : b00Point ∈ F := D1_subset_F b00Point_mem_D1
  have hyImage : y ∈ (g^[j]) '' F := ⟨b00Point, hbF, rfl⟩
  have hyBall : y ∈ Metric.ball fixedPoint ε := hN j le_rfl hyImage
  have hyU : y ∈ U := hball hyBall
  exact ⟨y, hyU, hyPort⟩

theorem closure_open_port_eq_F : closure PortG = F := by
  have hFclosed : IsClosed F := by
    simpa only [F, A, B] using
      (R148ActualCofinalStoppingCores.whole_planeCell_isCompact aBlocks).isClosed.inter
        (R148ActualCofinalStoppingCores.whole_planeCell_isCompact bBlocks).isClosed
  apply Set.Subset.antisymm
  · exact closure_minimal (fun x hx => hx.1) hFclosed
  · intro x hx
    rw [F_eq_fixedPoint_union_iterated_pieces] at hx
    rcases hx with hx | hx
    · rw [mem_singleton_iff.mp hx]
      exact fixedPoint_mem_closure_open_port
    · obtain ⟨j, i, hxi⟩ := mem_iUnion₂.mp hx
      exact wholePieceCarrier_subset_closure_open_port j i hxi

theorem actual_open_port_dense_in_F :
    Dense (Subtype.val ⁻¹' PortG : Set ↥F) := by
  have himage :
      (Subtype.val : ↥F → stablePlane) ''
          (Subtype.val ⁻¹' PortG : Set ↥F) = PortG := by
    apply Set.Subset.antisymm
    · rintro z ⟨y, hy, rfl⟩
      exact hy
    · intro z hz
      exact ⟨⟨z, hz.1⟩, hz, rfl⟩
  rw [dense_iff_closure_eq,
    IsInducing.subtypeVal.closure_eq_preimage_closure_image, himage,
    closure_open_port_eq_F]
  ext x
  simp only [mem_preimage, mem_univ, iff_true]
  exact x.property

end RauzyN4.R148ActualRecursiveOpenPortDensity
