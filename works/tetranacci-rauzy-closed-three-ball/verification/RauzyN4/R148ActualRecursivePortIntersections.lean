import RauzyN4.R148ActualRecursivePortRootIdentifications
import RauzyN4.R148ActualRecursiveOpenPortGeometry
import RauzyN4.PerimeterSeams
import RauzyN4.ColouredRootCharts
import Mathlib.Tactic

/-!
UNVERIFIED_BY_NATIVE_WORKER

Complete actual intersections of the four recursive-port disk pieces.
The two B00 aliases are preserved. The second has a genuine unselected
whole-cell address and is excluded from the actual open port. All six
pair identities concern WHOLE sets; their open cuts are obtained by
literal intersection with the unchanged G. No whole-arc retention,
finite-component claim for an open arc cut, or pi1 generation is inferred.
-/

noncomputable section
open Set Filter Topology
open scoped Classical

namespace RauzyN4.R148ActualRecursivePortIntersections
open OriginalStopping AffineCylinderInteriors
open R148ActualRecursivePortAffine R148ActualRecursivePortDecomposition
open R148ActualRecursivePortRootIdentifications

set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000

local notation "PortG" => RauzyN4.R148ActualRecursivePortAffine.G

/- The second B00 alias is in the UNSELECTED complete cell 11010.
   Actual kernelPoint membership, not just an affine numerical equality,
   supplies membership in the WHOLE cell. -/

def rejectedB00Blocks : OriginalStopping.Blocks := [2, 1]

theorem b00OtherPoint_eq_rejected_cell_image :
    b00OtherPoint = wordHomeomorph (word rejectedB00Blocks) (kernelPoint 27) := by
  apply Subtype.ext
  change RauzyN4.affineWord (word (bBlocks ++ [0, 0]))
    (Coloured.Kernel.witnessPoint 70) =
      RauzyN4.affineWord (word rejectedB00Blocks)
        (Coloured.Kernel.witnessPoint 27)
  unfold Coloured.Kernel.witnessPoint
  rw [affineWord_rationalPoint, affineWord_rationalPoint]
  congr 1
  decide

theorem b00OtherPoint_mem_rejected_whole_cell :
    b00OtherPoint ∈ planeCell rejectedB00Blocks := by
  rw [b00OtherPoint_eq_rejected_cell_image]
  exact kernelPoint_image_mem rejectedB00Blocks 27

theorem aBlocks_stopsAt_five : StopsAt 5 aBlocks := by
  refine ⟨by decide, by decide, ?_⟩
  intro _
  decide

theorem bBlocks_stopsAt_five : StopsAt 5 bBlocks := by
  refine ⟨by decide, by decide, ?_⟩
  intro _
  decide

theorem rejectedB00Blocks_stopsAt_five : StopsAt 5 rejectedB00Blocks := by
  refine ⟨by decide, by decide, ?_⟩
  intro _
  decide

theorem rejected_cell_interior_disjoint_pair :
    Disjoint (interior (planeCell rejectedB00Blocks)) (A ∪ B) := by
  have hr : rejectedB00Blocks ∈ stoppingWords 5 :=
    (mem_stoppingWords 5 rejectedB00Blocks).mpr rejectedB00Blocks_stopsAt_five
  have ha : aBlocks ∈ stoppingWords 5 :=
    (mem_stoppingWords 5 aBlocks).mpr aBlocks_stopsAt_five
  have hb : bBlocks ∈ stoppingWords 5 :=
    (mem_stoppingWords 5 bBlocks).mpr bBlocks_stopsAt_five
  have hA : Disjoint (interior (planeCell rejectedB00Blocks)) A :=
    R148ActualStoppingLayerHit.stopping_layer_non_invasion
      5 rejectedB00Blocks aBlocks hr ha (by decide)
  have hB : Disjoint (interior (planeCell rejectedB00Blocks)) B :=
    R148ActualStoppingLayerHit.stopping_layer_non_invasion
      5 rejectedB00Blocks bBlocks hr hb (by decide)
  apply Set.disjoint_left.mpr
  intro x hx hAB
  rcases hAB with hxA | hxB
  · exact Set.disjoint_left.mp hA hx hxA
  · exact Set.disjoint_left.mp hB hx hxB

theorem b00OtherPoint_not_mem_interior_pair :
    b00OtherPoint ∉ interior (A ∪ B) := by
  intro hp
  have hcl : b00OtherPoint ∈ closure (interior (planeCell rejectedB00Blocks)) := by
    rw [planeCell_regular_closed]
    exact b00OtherPoint_mem_rejected_whole_cell
  obtain ⟨z, hzPair, hzCell⟩ :=
    mem_closure_iff.mp hcl (interior (A ∪ B)) isOpen_interior hp
  exact Set.disjoint_left.mp rejected_cell_interior_disjoint_pair
    hzCell (interior_subset hzPair)

theorem b00OtherPoint_not_mem_open_port : b00OtherPoint ∉ PortG := by
  intro hp
  exact b00OtherPoint_not_mem_interior_pair hp.2

theorem B00_actual_open_cut_eq :
    (A ∩ cellB [0, 0]) ∩ PortG = ({b00Point} : Set stablePlane) ∩ PortG := by
  rw [A_inter_B00_eq_pair]
  ext x
  constructor
  · rintro ⟨hx, hxG⟩
    rcases Set.mem_insert_iff.mp hx with hX | hZ
    · exact ⟨hX, hxG⟩
    · have he : x = b00OtherPoint := Set.mem_singleton_iff.mp hZ
      exact (b00OtherPoint_not_mem_open_port (he ▸ hxG)).elim
  · rintro ⟨hx, hxG⟩
    exact ⟨Set.mem_insert_iff.mpr (Or.inl (Set.mem_singleton_iff.mp hx)), hxG⟩

theorem B00_actual_open_cut_subsingleton :
    ((A ∩ cellB [0, 0]) ∩ PortG).Subsingleton := by
  rw [B00_actual_open_cut_eq]
  exact Set.subsingleton_singleton.anti Set.inter_subset_left

theorem B00_actual_open_cut_finite : ((A ∩ cellB [0, 0]) ∩ PortG).Finite :=
  B00_actual_open_cut_subsingleton.finite

private theorem components_subsingleton_of_set {S : Set stablePlane}
    (hS : S.Subsingleton) : Subsingleton (ConnectedComponents ↥S) := by
  constructor
  intro a b
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
  have he : x = y := Subtype.ext (hS x.property y.property)
  exact congrArg (fun z : ↥S => ConnectedComponents.mk z) he

theorem B00_actual_open_cut_components_subsingleton :
    Subsingleton (ConnectedComponents ↥((A ∩ cellB [0, 0]) ∩ PortG)) :=
  components_subsingleton_of_set B00_actual_open_cut_subsingleton

/- Whole affine coordinates for the pair identities. -/

def a0Map : stablePlane ≃ₜ stablePlane := wordHomeomorph (word a0Blocks)
def b0110Map : stablePlane ≃ₜ stablePlane := wordHomeomorph (word b0110Blocks)
def planeRootJoint (U : Finset (Fin 12)) : Set stablePlane :=
  Subtype.val ⁻¹' rootJointSet U

theorem b0110Map_eq_a0Map_branch (x : stablePlane) :
    b0110Map x = a0Map (planeBranch (Coloured.Kernel.carryVector 29) x) :=
  wordHomeomorph_comp_planeBranch (word a0Blocks) (word b0110Blocks)
    (Coloured.Kernel.carryVector 29) (by decide) (by decide) x

private theorem root_shift_mem_zero (r : Fin 12)
    (hr : ∀ i : Coloured.Colour, ∀ j : Fin 3,
      0 < Coloured.Kernel.rank (Coloured.Kernel.rootPairId r i j.succ))
    {x : R4} (hx : x ∈ rootContact r) :
    x - proj (rootAt r) ∈ Coloured.tile 0 := by
  rw [Coloured.Kernel.root_sixteen_charts] at hx
  obtain ⟨i, j, hij⟩ := Set.mem_iUnion₂.mp hx
  fin_cases j
  · exact hij.2
  · have hij' : x ∈ Coloured.Kernel.rootChart r i 1 := hij
    rw [(Coloured.Kernel.rootChart_empty_iff r i 1).mpr (hr i 0)] at hij'
    exact hij'.elim
  · have hij' : x ∈ Coloured.Kernel.rootChart r i 2 := hij
    rw [(Coloured.Kernel.rootChart_empty_iff r i 2).mpr (hr i 1)] at hij'
    exact hij'.elim
  · have hij' : x ∈ Coloured.Kernel.rootChart r i 3 := hij
    rw [(Coloured.Kernel.rootChart_empty_iff r i 3).mpr (hr i 2)] at hij'
    exact hij'.elim

private theorem root9_shift_mem_zero {x : R4} (hx : x ∈ rootContact 9) :
    x - proj (rootAt 9) ∈ Coloured.tile 0 :=
  root_shift_mem_zero 9 (by decide) hx

private theorem root10_shift_mem_zero {x : R4} (hx : x ∈ rootContact 10) :
    x - proj (rootAt 10) ∈ Coloured.tile 0 :=
  root_shift_mem_zero 10 (by decide) hx

private theorem H_image_mem_iff {x : R4} (hx : x ∈ stablePlane) :
    H x ∈ H '' originalTile ↔ x ∈ originalTile := by
  constructor
  · rintro ⟨y, hy, he⟩
    have he' : y = x := H_injective_on_plane (originalTile_subset_plane hy) hx he
    exact he' ▸ hy
  · intro hy
    exact ⟨x, hy, rfl⟩

private theorem branch29_difference (r : Fin 12) (q : Z4)
    (hq : IsA3 q)
    (hM : integerM q = rootAt r - Coloured.Kernel.carryVector 29)
    (x : stablePlane) :
    (planeBranch (Coloured.Kernel.carryVector 29) x : R4) - proj (rootAt r) =
      H ((x : R4) - latticeVec q) := by
  have hshift : H (proj q) = proj (rootAt r) - proj (Coloured.Kernel.carryVector 29) := by
    rw [← proj_integerM, hM, proj_sub]
  have hsub : H ((x : R4) - proj q) = H (x : R4) - H (proj q) := by
    simp [H, M_sub, P_sub]
  rw [← proj_on_a3 hq, hsub, hshift]
  change proj (Coloured.Kernel.carryVector 29) + H (x : R4) - proj (rootAt r) =
    H (x : R4) - (proj (rootAt r) - proj (Coloured.Kernel.carryVector 29))
  abel

/- The affine equality below recognizes the ENTIRE extra translated tile.
   It is not a condition about one displayed point or one address. -/
private theorem b0110_mem_a0_root_iff (r : Fin 12) (q : Z4)
    (hq : IsA3 q)
    (hM : integerM q = rootAt r - Coloured.Kernel.carryVector 29)
    (hz : ∀ x ∈ rootContact r, x - proj (rootAt r) ∈ Coloured.tile 0)
    (y : stablePlane) (hy : y ∈ planeRoot 10) :
    b0110Map y ∈ a0Map '' planeRoot r ↔ (y : R4) ∈ translatedTile q := by
  have hm : planeBranch (Coloured.Kernel.carryVector 29) y ∈ mixedOverlap 29 := by
    rw [mixedOverlap29_eq_plane_root_image]
    exact ⟨y, hy, rfl⟩
  have hT : (planeBranch (Coloured.Kernel.carryVector 29) y : R4) ∈ originalTile := hm.1
  have hs : (y : R4) - latticeVec q ∈ stablePlane :=
    stable_difference y.property (latticeVec_mem hq)
  constructor
  · rintro ⟨x, hx, he⟩
    have he' : x = planeBranch (Coloured.Kernel.carryVector 29) y :=
      a0Map.injective (he.trans (b0110Map_eq_a0Map_branch y))
    have hx' : (planeBranch (Coloured.Kernel.carryVector 29) y : R4) ∈ rootContact r :=
      he' ▸ hx
    have hzero := hz _ hx'
    change _ ∈ H '' originalTile at hzero
    rw [branch29_difference r q hq hM y] at hzero
    exact (H_image_mem_iff hs).mp hzero
  · intro hyq
    have hzero : (planeBranch (Coloured.Kernel.carryVector 29) y : R4) -
        proj (rootAt r) ∈ Coloured.tile 0 := by
      change _ ∈ H '' originalTile
      rw [branch29_difference r q hq hM y]
      exact ⟨(y : R4) - latticeVec q, hyq, rfl⟩
    have hroot : planeBranch (Coloured.Kernel.carryVector 29) y ∈ planeRoot r := by
      refine ⟨hT, ?_⟩
      change _ - latticeVec (rootAt r) ∈ originalTile
      rw [← proj_on_a3 (rootAt_a3 r)]
      exact Coloured.tile_subset 0 hzero
    exact ⟨_, hroot, (b0110Map_eq_a0Map_branch y).symm⟩

private theorem mem_planeRootJoint_pair (x : stablePlane) (r s : Fin 12) :
    x ∈ planeRootJoint {r, s} ↔ x ∈ planeRoot r ∧ x ∈ planeRoot s := by
  rw [planeRootJoint, Set.mem_preimage, rootJoint_pair_mem]
  change ((x : R4) ∈ originalTile ∧ (x : R4) ∈ translatedTile (rootAt r) ∧
      (x : R4) ∈ translatedTile (rootAt s)) ↔
    (((x : R4) ∈ originalTile ∧ (x : R4) ∈ translatedTile (rootAt r)) ∧
      ((x : R4) ∈ originalTile ∧ (x : R4) ∈ translatedTile (rootAt s)))
  tauto

theorem D1_inter_D2_whole :
    D1 ∩ D2 = b0110Map '' planeRootJoint {5, 10} := by
  rw [D1_eq_whole_root9_image, D2_eq_whole_root10_image]
  change (a0Map '' planeRoot 9) ∩ (b0110Map '' planeRoot 10) = _
  ext x
  constructor
  · rintro ⟨hx1, y, hy, he⟩
    have hy5 : (y : R4) ∈ translatedTile (rootAt 5) :=
      (b0110_mem_a0_root_iff 9 (rootAt 5) (rootAt_a3 5) (by decide)
        (fun z hz => root9_shift_mem_zero hz) y hy).mp (he.symm ▸ hx1)
    refine ⟨y, (mem_planeRootJoint_pair y 5 10).mpr ⟨?_, hy⟩, he⟩
    exact ⟨hy.1, hy5⟩
  · rintro ⟨y, hy, he⟩
    obtain ⟨hy5, hy10⟩ := (mem_planeRootJoint_pair y 5 10).mp hy
    have hx1 := (b0110_mem_a0_root_iff 9 (rootAt 5) (rootAt_a3 5) (by decide)
      (fun z hz => root9_shift_mem_zero hz) y hy10).mpr hy5.2
    exact ⟨he ▸ hx1, y, hy10, he⟩

theorem D1_inter_D4_whole :
    D1 ∩ D4 = a0Map '' planeRootJoint {9, 10} := by
  rw [D1_eq_whole_root9_image, D4_eq_whole_root10_image]
  change (a0Map '' planeRoot 9) ∩ (a0Map '' planeRoot 10) = _
  rw [← Set.image_inter a0Map.injective]
  congr 1
  ext x
  exact (mem_planeRootJoint_pair x 9 10).symm

theorem D2_inter_D3_whole :
    D2 ∩ D3 = b0110Map '' planeRootJoint {10, 11} := by
  rw [D2_eq_whole_root10_image, D3_eq_whole_root11_image]
  change (b0110Map '' planeRoot 10) ∩ (b0110Map '' planeRoot 11) = _
  rw [← Set.image_inter b0110Map.injective]
  congr 1
  ext x
  exact (mem_planeRootJoint_pair x 10 11).symm

private theorem D1_subset_a0 : D1 ⊆ planeCell a0Blocks := by
  rw [D1_eq_whole_root9_image, planeCell_eq_homeomorph_image]
  apply Set.image_mono
  intro x hx
  simpa only [planeTranslate, translatedTile_zero, Set.mem_setOf_eq] using hx.1

private theorem D4_subset_a0 : D4 ⊆ planeCell a0Blocks := by
  rw [D4_eq_whole_root10_image, planeCell_eq_homeomorph_image]
  apply Set.image_mono
  intro x hx
  simpa only [planeTranslate, translatedTile_zero, Set.mem_setOf_eq] using hx.1

private theorem D3_subset_b0110 : D3 ⊆ planeCell b0110Blocks := fun _ hx => hx.2

private theorem D1_inter_D3_subset_D2 : D1 ∩ D3 ⊆ D2 := by
  intro x hx
  exact ⟨D1_subset_a0 hx.1, D3_subset_b0110 hx.2⟩

private theorem rootJoint_5_10_11_empty : rootJointSet {5, 10, 11} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have ha := (root_joint_nonempty_iff (by simp : ({5, 10, 11} : Finset (Fin 12)).Nonempty)).mp
    ⟨x, hx⟩
  exact (by decide : ({5, 10, 11} : Finset (Fin 12)) ∉ allowedRootFamilies) ha

theorem D1_inter_D3_whole_empty : D1 ∩ D3 = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hx12 : x ∈ D1 ∩ D2 := ⟨hx.1, D1_inter_D3_subset_D2 hx⟩
  rw [D1_inter_D2_whole] at hx12
  obtain ⟨y, hy, he⟩ := hx12
  have hx3 := hx.2
  rw [D3_eq_whole_root11_image] at hx3
  obtain ⟨z, hz, hez⟩ := hx3
  have heyz : y = z := b0110Map.injective (he.trans hez.symm)
  have hy11 : y ∈ planeRoot 11 := heyz.symm ▸ hz
  obtain ⟨hy5, hy10⟩ := (mem_planeRootJoint_pair y 5 10).mp hy
  have hall : (y : R4) ∈ rootJointSet {5, 10, 11} := by
    change ∀ q ∈ rootFamily {5, 10, 11}, (y : R4) ∈ translatedTile q
    intro q hq
    change q ∈ insert 0 (({5, 10, 11} : Finset (Fin 12)).image rootAt) at hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · simpa only [translatedTile_zero] using hy5.1
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · exact hy5.2
      · exact hy10.2
      · exact hy11.2
  rw [rootJoint_5_10_11_empty] at hall
  exact hall.elim

/- The D2/D4 meeting is the ENTIRE balanced singleton, transported at the
   same b0110 coordinates. -/

def meetingBalanced : Z4 := ![1, -1, -1, 1]
def meetingMask : Fin 4 → Bool := ![true, false, false, true]
def meetingPoint : stablePlane := ⟨periodicPoint meetingMask, periodicPoint_mem_plane _⟩

private theorem meetingPoint_mem_root10 : meetingPoint ∈ planeRoot 10 := by
  refine ⟨periodicPoint_mem_tile meetingMask (by decide), ?_⟩
  exact (periodicPoint_tile_iff
    (by decide : meetingMask ∈ nontrivialPeriods) (rootAt_a3 10)).mpr (by decide)

private theorem meetingPoint_eq_kernel91 : meetingPoint = kernelPoint 91 := by
  apply Subtype.ext
  change periodicPoint meetingMask = Coloured.Kernel.rationalPoint (Coloured.Kernel.witnessNum 91)
  rw [periodicPoint_as_thirdPoint]
  have he : periodNumerator meetingMask = Coloured.Kernel.witnessNum 91 := by decide
  rw [he]
  norm_num [thirdPoint, Coloured.Kernel.rationalPoint, Coloured.Kernel.witnessDenominator]

private theorem b0110_meetingPoint_eq_b00Point : b0110Map meetingPoint = b00Point := by
  rw [meetingPoint_eq_kernel91]
  exact b00Point_eq_B0110_image.symm

private theorem balanced_meeting_singleton :
    originalTile ∩ translatedTile meetingBalanced = {(meetingPoint : R4)} := by
  rw [balanced_contact_eq_singleton (by decide : meetingBalanced ∈ sixBalanced)]
  have hm : positiveMask meetingBalanced = meetingMask := by decide
  rw [balancedPoint, hm]
  rfl

theorem D2_inter_D4_whole_singleton : D2 ∩ D4 = {b00Point} := by
  rw [D2_eq_whole_root10_image, D4_eq_whole_root10_image]
  change (b0110Map '' planeRoot 10) ∩ (a0Map '' planeRoot 10) = _
  ext x
  constructor
  · rintro ⟨⟨y, hy, he⟩, hx4⟩
    have hyB : (y : R4) ∈ translatedTile meetingBalanced :=
      (b0110_mem_a0_root_iff 10 meetingBalanced (by decide) (by decide)
        (fun z hz => root10_shift_mem_zero hz) y hy).mp (he.symm ▸ hx4)
    have hyEq : y = meetingPoint := by
      apply Subtype.ext
      have hm : (y : R4) ∈ originalTile ∩ translatedTile meetingBalanced := ⟨hy.1, hyB⟩
      rw [balanced_meeting_singleton] at hm
      exact hm
    have hxe : x = b00Point :=
      he.symm.trans ((congrArg b0110Map hyEq).trans b0110_meetingPoint_eq_b00Point)
    exact hxe
  · intro hx
    have hxEq : x = b00Point := hx
    subst x
    rw [← b0110_meetingPoint_eq_b00Point]
    refine ⟨⟨meetingPoint, meetingPoint_mem_root10, rfl⟩, ?_⟩
    apply (b0110_mem_a0_root_iff 10 meetingBalanced (by decide) (by decide)
      (fun z hz => root10_shift_mem_zero hz) meetingPoint meetingPoint_mem_root10).mpr
    have hm := (balancedPoint_mem (by decide : meetingBalanced ∈ sixBalanced)).2
    have he : positiveMask meetingBalanced = meetingMask := by decide
    simpa only [balancedPoint, he, meetingPoint] using hm

theorem b00Point_not_mem_D3 : b00Point ∉ D3 := by
  intro hx
  rw [D3_eq_whole_root11_image, ← b0110_meetingPoint_eq_b00Point] at hx
  obtain ⟨y, hy, he⟩ := hx
  have he' : y = meetingPoint := b0110Map.injective he
  have hm : periodicPoint meetingMask ∈ translatedTile (rootAt 11) := (he' ▸ hy).2
  have hs := (periodicPoint_tile_iff
    (by decide : meetingMask ∈ nontrivialPeriods) (rootAt_a3 11)).mp hm
  exact (by decide : rootAt 11 ∉ periodicStar meetingMask) hs

theorem D3_inter_D4_whole_empty : D3 ∩ D4 = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hx2 : x ∈ D2 := ⟨D4_subset_a0 hx.2, D3_subset_b0110 hx.1⟩
  have hx24 : x ∈ D2 ∩ D4 := ⟨hx2, hx.2⟩
  rw [D2_inter_D4_whole_singleton] at hx24
  exact b00Point_not_mem_D3 ((Set.mem_singleton_iff.mp hx24) ▸ hx.1)

/- Literal open cuts. A full arc intersected with G is left as that actual
   set. No arbitrary-open-subset component claim is added. -/

def openPiece (i : Fin 4) : Set stablePlane := pieceSet i ∩ PortG

private theorem cut_pair (S T : Set stablePlane) :
    (S ∩ PortG) ∩ (T ∩ PortG) = (S ∩ T) ∩ PortG := by
  ext x
  simp only [Set.mem_inter_iff]
  tauto

theorem openPiece0_inter1 :
    openPiece 0 ∩ openPiece 1 = (b0110Map '' planeRootJoint {5, 10}) ∩ PortG := by
  change (D1 ∩ PortG) ∩ (D2 ∩ PortG) = _
  rw [cut_pair, D1_inter_D2_whole]

theorem openPiece0_inter2_empty : openPiece 0 ∩ openPiece 2 = ∅ := by
  change (D1 ∩ PortG) ∩ (D3 ∩ PortG) = _
  rw [cut_pair, D1_inter_D3_whole_empty, Set.empty_inter]

theorem openPiece0_inter3 :
    openPiece 0 ∩ openPiece 3 = (a0Map '' planeRootJoint {9, 10}) ∩ PortG := by
  change (D1 ∩ PortG) ∩ (D4 ∩ PortG) = _
  rw [cut_pair, D1_inter_D4_whole]

theorem openPiece1_inter2 :
    openPiece 1 ∩ openPiece 2 = (b0110Map '' planeRootJoint {10, 11}) ∩ PortG := by
  change (D2 ∩ PortG) ∩ (D3 ∩ PortG) = _
  rw [cut_pair, D2_inter_D3_whole]

theorem openPiece1_inter3 :
    openPiece 1 ∩ openPiece 3 = ({b00Point} : Set stablePlane) ∩ PortG := by
  change (D2 ∩ PortG) ∩ (D4 ∩ PortG) = _
  rw [cut_pair, D2_inter_D4_whole_singleton]

theorem openPiece2_inter3_empty : openPiece 2 ∩ openPiece 3 = ∅ := by
  change (D3 ∩ PortG) ∩ (D4 ∩ PortG) = _
  rw [cut_pair, D3_inter_D4_whole_empty, Set.empty_inter]

theorem openPiece1_inter3_subsingleton : (openPiece 1 ∩ openPiece 3).Subsingleton := by
  rw [openPiece1_inter3]
  exact Set.subsingleton_singleton.anti Set.inter_subset_left

theorem openPiece1_inter3_finite : (openPiece 1 ∩ openPiece 3).Finite :=
  openPiece1_inter3_subsingleton.finite

theorem openPiece1_inter3_components_subsingleton :
    Subsingleton (ConnectedComponents ↥(openPiece 1 ∩ openPiece 3)) :=
  components_subsingleton_of_set openPiece1_inter3_subsingleton

/- Same-level iterate transport uses only the injectivity of the SAME
   actual ambient map. No inverse invariance of G is asserted. -/

theorem iterated_open_pair_intersection (j : ℕ) (i k : Fin 4) :
    (((g^[j]) '' pieceSet i) ∩ PortG) ∩ (((g^[j]) '' pieceSet k) ∩ PortG) =
      ((g^[j]) '' (pieceSet i ∩ pieceSet k)) ∩ PortG := by
  rw [cut_pair, ← Set.image_inter (g.injective.iterate j)]

theorem iterated_D1_D3_open_cut_empty (j : ℕ) :
    (((g^[j]) '' D1) ∩ PortG) ∩ (((g^[j]) '' D3) ∩ PortG) = ∅ := by
  rw [cut_pair, ← Set.image_inter (g.injective.iterate j),
    D1_inter_D3_whole_empty, Set.image_empty, Set.empty_inter]

theorem iterated_D3_D4_open_cut_empty (j : ℕ) :
    (((g^[j]) '' D3) ∩ PortG) ∩ (((g^[j]) '' D4) ∩ PortG) = ∅ := by
  rw [cut_pair, ← Set.image_inter (g.injective.iterate j),
    D3_inter_D4_whole_empty, Set.image_empty, Set.empty_inter]

theorem iterated_D2_D4_open_cut_eq (j : ℕ) :
    (((g^[j]) '' D2) ∩ PortG) ∩ (((g^[j]) '' D4) ∩ PortG) =
      ({(g^[j]) b00Point} : Set stablePlane) ∩ PortG := by
  rw [cut_pair, ← Set.image_inter (g.injective.iterate j),
    D2_inter_D4_whole_singleton, Set.image_singleton]

theorem iterated_D2_D4_open_cut_components_subsingleton (j : ℕ) :
    Subsingleton (ConnectedComponents
      ↥((((g^[j]) '' D2) ∩ PortG) ∩ (((g^[j]) '' D4) ∩ PortG))) := by
  apply components_subsingleton_of_set
  rw [iterated_D2_D4_open_cut_eq]
  exact Set.subsingleton_singleton.anti Set.inter_subset_left

end RauzyN4.R148ActualRecursivePortIntersections
