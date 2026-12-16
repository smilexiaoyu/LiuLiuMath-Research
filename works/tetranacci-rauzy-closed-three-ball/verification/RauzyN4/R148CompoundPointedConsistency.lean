import RauzyN4.R148AffineRootMemberBoundary
import RauzyN4.RootComplementTopology

/-! Diagnostic candidate.  Exact whole-parent, whole-intersection,
and pointed identities for the compound-parent audit.  The finite checks
are interpreted by the existing original-set APIs; no diagnostic table,
punctured homology value, or disk-side uniqueness statement is an input.

In particular, membership of the marked point in K7 is NOT asserted.
It is reduced to membership in the actual coloured tile 0, which must
not be confused with membership in the uncoloured originalTile.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148CompoundPointedConsistency
open Coloured.Common Coloured.Common.Cofaces
open R148AffineRootMemberBoundary

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000

abbrev ParentId := OccurrenceData.ParentId

def shift110 : Z4 := ![1,-1,1,0]
def markerNumeratorA : Z4 := ![0,0,-3,0]
def markerNumeratorB : Z4 := ![1,1,-2,-2]
def markerNumeratorD : Z4 := ![0,0,0,-3]
def markerA : R4 := Coloured.Kernel.rationalPoint markerNumeratorA
def markerB : R4 := Coloured.Kernel.rationalPoint markerNumeratorB
def markerD : R4 := Coloured.Kernel.rationalPoint markerNumeratorD

/-- Parent labels and contact-state labels are kept distinct. -/
theorem relevant_state_bindings :
    OccurrenceData.parentId 7 = 8 ∧ OccurrenceData.parentId 35 = 50 ∧
      ArcData.arcId 9 = 71 := by decide +kernel

private theorem branch_zero : branchAffine (0 : Z4) = H := by
  funext x
  simp only [branchAffine,proj_zero,zero_add]

private theorem word_cons_image (l : Z4) (L : List Z4) (A : Set R4) :
    R148AffineRootMemberBoundary.affineWord (l::L) '' A = branchAffine l '' (R148AffineRootMemberBoundary.affineWord L '' A) := by
  rw [Set.image_image]
  rfl

private theorem single_image (p t : ParentId) (l : Z4)
    (hc : (∀ j : Fin 5, ParentData.childParent p j = t) ∧
      (∀ j : Fin 5, Parents.label p j = l)) :
    Parents.K p = branchAffine l '' Parents.K t := by
  have h := Parents.singleChild_image p t hc.1
    (fun j => (hc.2 j).trans (hc.2 0).symm)
  rwa [hc.2 0] at h

theorem K7_single_full : Parents.K 7 = H '' Parents.K 12 := by
  have h := single_image 7 12 0 (by
    constructor <;> intro j <;> fin_cases j <;> decide +kernel)
  rwa [branch_zero] at h

theorem K12_single_full : Parents.K 12 = H '' Parents.K 24 := by
  have h := single_image 12 24 0 (by
    constructor <;> intro j <;> fin_cases j <;> decide +kernel)
  rwa [branch_zero] at h

theorem K24_single_full : Parents.K 24 = branchAffine shift110 '' Parents.K 22 :=
  single_image 24 22 shift110 (by
    constructor <;> intro j <;> fin_cases j <;> decide +kernel)

theorem K35_single_full : Parents.K 35 = branchAffine shift0 '' Parents.K 30 :=
  single_image 35 30 shift0 (by
    constructor <;> intro j <;> fin_cases j <;> decide +kernel)

theorem K36_single_full : Parents.K 36 = branchAffine shift0 '' Parents.K 32 :=
  single_image 36 32 shift0 (by
    constructor <;> intro j <;> fin_cases j <;> decide +kernel)

theorem K22_full_root9 : Parents.K 22 = rootContact 9 := by
  have h := member_full_image (4 : RootMemberId)
  change Parents.K 22 = R148AffineRootMemberBoundary.affineWord [] '' rootContact 9 at h
  simpa only [R148AffineRootMemberBoundary.affineWord,Set.image_id'] using h

theorem K30_full_root9 :
    Parents.K 30 = R148AffineRootMemberBoundary.affineWord [shift0] '' rootContact 9 := by
  exact member_full_image (7 : RootMemberId)

/-- Every infinite address and every absorbed finite exit is retained. -/
theorem K7_full_root9 :
    Parents.K 7 = R148AffineRootMemberBoundary.affineWord [0,0,shift110] '' rootContact 9 := by
  rw [K7_single_full,K12_single_full,K24_single_full,K22_full_root9,
    word_cons_image,word_cons_image,word_cons_image]
  simp only [R148AffineRootMemberBoundary.affineWord,Set.image_id',branch_zero]

theorem K35_full_root9 :
    Parents.K 35 = R148AffineRootMemberBoundary.affineWord [shift0,shift0] '' rootContact 9 := by
  rw [K35_single_full,K30_full_root9,Set.image_image]
  rfl

def root9K7Homeomorph : ↥(rootContact 9) ≃ₜ ↥(Parents.K 7) :=
  (compactImageHomeomorph (rootContact_isCompact 9)
    (R148AffineRootMemberBoundary.affineWord [0,0,shift110]) (affineWord_continuous _)
    ((affineWord_injOn _).mono (rootContact_subset_plane 9))).trans
      (Homeomorph.setCongr K7_full_root9.symm)

def root9K35Homeomorph : ↥(rootContact 9) ≃ₜ ↥(Parents.K 35) :=
  (compactImageHomeomorph (rootContact_isCompact 9)
    (R148AffineRootMemberBoundary.affineWord [shift0,shift0]) (affineWord_continuous _)
    ((affineWord_injOn _).mono (rootContact_subset_plane 9))).trans
      (Homeomorph.setCongr K35_full_root9.symm)

theorem root9K7Homeomorph_val (q : rootContact 9) :
    (root9K7Homeomorph q : R4) = R148AffineRootMemberBoundary.affineWord [0,0,shift110] q := rfl

theorem root9K35Homeomorph_val (q : rootContact 9) :
    (root9K35Homeomorph q : R4) = R148AffineRootMemberBoundary.affineWord [shift0,shift0] q := rfl

private theorem coloured_pair_subset_root (p : ParentId) (r : Fin 12)
    (i j : Coloured.Colour)
    (hc : Data.config (OccurrenceData.parentId p) = [(i,0),(j,rootAt r)]) :
    Parents.K p ⊆ rootContact r := by
  intro x hx
  change x ∈ realize (Data.config (OccurrenceData.parentId p)) at hx
  rw [hc] at hx
  have hi : x ∈ Coloured.tile i := by
    simpa only [proj_zero,sub_zero] using hx.2 (i,0) (by simp)
  have hj : x - proj (rootAt r) ∈ Coloured.tile j :=
    hx.2 (j,rootAt r) (by simp)
  refine ⟨Coloured.tile_subset i hi,?_⟩
  change x - latticeVec (rootAt r) ∈ originalTile
  have hp : proj (rootAt r) = latticeVec (rootAt r) :=
    P_eq_self (latticeVec_mem (rootAt_a3 r))
  rw [← hp]
  exact Coloured.tile_subset j hj

theorem K7_subset_root6 : Parents.K 7 ⊆ rootContact 6 :=
  coloured_pair_subset_root 7 6 0 2 (by decide +kernel)

theorem K35_subset_root6 : Parents.K 35 ⊆ rootContact 6 :=
  coloured_pair_subset_root 35 6 3 2 (by decide +kernel)

theorem K32_subset_root10 : Parents.K 32 ⊆ rootContact 10 :=
  coloured_pair_subset_root 32 10 2 0 (by decide +kernel)

theorem K36_subset_root8 : Parents.K 36 ⊆ rootContact 8 :=
  coloured_pair_subset_root 36 8 3 1 (by decide +kernel)

theorem K37_subset_root11 : Parents.K 37 ⊆ rootContact 11 :=
  coloured_pair_subset_root 37 11 3 0 (by decide +kernel)

private theorem placed_zero (p : ParentId) : placed (p,0) = Parents.K p := by
  ext x
  rw [placed_mem]
  simp only [proj_zero,sub_zero]

private theorem pair_intersection (p q : ParentId) (s : Data.StateId)
    (hc : SamePlacements (fullFamily [(p,0),(q,0)]) (Data.config s)) :
    Parents.K p ∩ Parents.K q = contact s := by
  rw [← joint_exact hc]
  ext x
  constructor
  · rintro ⟨hp,hq⟩
    refine ⟨Parents.K_plane p hp,?_⟩
    intro c hc
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl
    · simpa only [placed_zero] using hp
    · simpa only [placed_zero] using hq
  · rintro ⟨_,h⟩
    exact ⟨by simpa only [placed_zero] using h (p,0) (by simp),
      by simpa only [placed_zero] using h (q,0) (by simp)⟩

/-- No normalization shift is discarded: BOTH placements are actually zero. -/
theorem K7_inter_K35 : Parents.K 7 ∩ Parents.K 35 = ArcGeometry.originalArc 9 := by
  change Parents.K 7 ∩ Parents.K 35 = contact 71
  exact pair_intersection 7 35 71 (by decide +kernel)

theorem K14_inter_K31 : Parents.K 14 ∩ Parents.K 31 = ArcGeometry.originalArc 8 := by
  change Parents.K 14 ∩ Parents.K 31 = contact 68
  exact pair_intersection 14 31 68 (by decide +kernel)

theorem K14_inter_K36 : Parents.K 14 ∩ Parents.K 36 = ArcGeometry.originalArc 10 := by
  change Parents.K 14 ∩ Parents.K 36 = contact 72
  exact pair_intersection 14 36 72 (by decide +kernel)

private theorem point_of_slots {L : Family} {p : Z4} {bs : List Data.BankId}
    (h : ParentData.MembershipCertificate L p bs) :
    Coloured.Kernel.rationalPoint p ∈ realize L := by
  refine ⟨Coloured.Kernel.rationalPoint_plane _,?_⟩
  have hl : ∀ q ∈ L, ∃ b ∈ bs,
      Data.bankColour b = q.1 ∧ Data.bankNum b = p - (3 : ℤ) • q.2 := by
    induction h with
    | nil => simp
    | @cons q b L B hq htail ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨b,by simp,hq⟩
      · obtain ⟨c,hc,hh⟩ := ih x hx
        exact ⟨c,List.mem_cons_of_mem b hc,hh⟩
  intro q hq
  obtain ⟨b,_,hc,hnum⟩ := hl q hq
  have hb := bankPoint_mem b
  change Coloured.Kernel.rationalPoint (Data.bankNum b) ∈
    Coloured.tile (Data.bankColour b) at hb
  rwa [hc,hnum,rationalPoint_difference] at hb

/-- The two colour requirements are proved by separate actual infinite codes. -/
theorem markerD_mem_K35 : markerD ∈ Parents.K 35 := by
  change Coloured.Kernel.rationalPoint markerNumeratorD ∈
    realize (Data.config (OccurrenceData.parentId 35))
  exact point_of_slots (bs := [60,61]) (by decide +kernel)

theorem markerD_mem_K36 : markerD ∈ Parents.K 36 := by
  change Coloured.Kernel.rationalPoint markerNumeratorD ∈
    realize (Data.config (OccurrenceData.parentId 36))
  exact point_of_slots (bs := [60,62]) (by decide +kernel)

theorem markerB_mem_K31 : markerB ∈ Parents.K 31 := by
  change Coloured.Kernel.rationalPoint markerNumeratorB ∈
    realize (Data.config (OccurrenceData.parentId 31))
  exact point_of_slots (bs := [20,17]) (by decide +kernel)

theorem markerA_mem_K32 : markerA ∈ Parents.K 32 := by
  change Coloured.Kernel.rationalPoint markerNumeratorA ∈
    realize (Data.config (OccurrenceData.parentId 32))
  exact point_of_slots (bs := [61,59]) (by decide +kernel)

theorem markerB_mem_K32 : markerB ∈ Parents.K 32 := by
  change Coloured.Kernel.rationalPoint markerNumeratorB ∈
    realize (Data.config (OccurrenceData.parentId 32))
  exact point_of_slots (bs := [20,19]) (by decide +kernel)

theorem markerD_mem_K37 : markerD ∈ Parents.K 37 := by
  change Coloured.Kernel.rationalPoint markerNumeratorD ∈
    realize (Data.config (OccurrenceData.parentId 37))
  exact point_of_slots (bs := [60,59]) (by decide +kernel)

private theorem rationalPoint_eq_thirdPoint (n : Z4) :
    Coloured.Kernel.rationalPoint n = thirdPoint n := by
  unfold Coloured.Kernel.rationalPoint thirdPoint
  norm_num [Coloured.Kernel.witnessDenominator]

theorem branch02_markerD : branchAffine shift02 markerD = markerA := by
  exact (rationalPoint_affine (p := markerNumeratorA) (q := markerNumeratorD)
    (l := shift02) (by decide +kernel)).symm

theorem branch0_markerA : branchAffine shift0 markerA = markerD := by
  exact (rationalPoint_affine (p := markerNumeratorD) (q := markerNumeratorA)
    (l := shift0) (by decide +kernel)).symm

theorem short32cycle_markerA :
    branchAffine shift02 (branchAffine shift0 markerA) = markerA := by
  rw [branch0_markerA,branch02_markerD]

theorem branch02_markerB : branchAffine shift02 markerB = markerB := by
  exact (rationalPoint_affine (p := markerNumeratorB) (q := markerNumeratorB)
    (l := shift02) (by decide +kernel)).symm

theorem branch03_markerD : branchAffine shift03 markerD = markerD := by
  exact (rationalPoint_affine (p := markerNumeratorD) (q := markerNumeratorD)
    (l := shift03) (by decide +kernel)).symm

theorem K35_affine_marked_vertex :
    R148AffineRootMemberBoundary.affineWord [shift0,shift0] (perimeterVertex 9 2) = markerD := by
  rw [perimeterVertex,periodicPoint_as_thirdPoint,affineWord_thirdPoint]
  have hn : numeratorWord [shift0,shift0]
      (periodNumerator (perimeterMask 9 2)) = markerNumeratorD := by decide +kernel
  rw [hn]
  exact (rationalPoint_eq_thirdPoint _).symm

theorem markerD_eq_perimeterVertex6 : markerD = perimeterVertex 6 2 := by
  rw [perimeterVertex,periodicPoint_as_thirdPoint]
  have hn : periodNumerator (perimeterMask 6 2) = markerNumeratorD := by decide +kernel
  rw [hn]
  exact rationalPoint_eq_thirdPoint _

theorem markerD_mem_root6_perimeter : markerD ∈ rootPerimeter 6 := by
  rw [markerD_eq_perimeterVertex6]
  exact perimeterVertex_mem_full 6 2

theorem markerA_mem_root10_perimeter : markerA ∈ rootPerimeter 10 := by
  have h : markerA = perimeterVertex 10 2 := by
    rw [perimeterVertex,periodicPoint_as_thirdPoint]
    have hn : periodNumerator (perimeterMask 10 2) = markerNumeratorA := by decide +kernel
    rw [hn]
    exact rationalPoint_eq_thirdPoint _
  rw [h]
  exact perimeterVertex_mem_full 10 2

theorem markerB_mem_root10_perimeter : markerB ∈ rootPerimeter 10 := by
  have h : markerB = perimeterVertex 10 3 := by
    rw [perimeterVertex,periodicPoint_as_thirdPoint]
    have hn : periodNumerator (perimeterMask 10 3) = markerNumeratorB := by decide +kernel
    rw [hn]
    exact rationalPoint_eq_thirdPoint _
  rw [h]
  exact perimeterVertex_mem_full 10 3

theorem markerD_mem_root11_perimeter : markerD ∈ rootPerimeter 11 := by
  have h : markerD = perimeterVertex 11 2 := by
    rw [perimeterVertex,periodicPoint_as_thirdPoint]
    have hn : periodNumerator (perimeterMask 11 2) = markerNumeratorD := by decide +kernel
    rw [hn]
    exact rationalPoint_eq_thirdPoint _
  rw [h]
  exact perimeterVertex_mem_full 11 2

theorem markerD_ne_arc9_left : markerD ≠ ArcGeometry.point 9 0 := by
  intro he
  change Coloured.Kernel.rationalPoint markerNumeratorD =
    Coloured.Kernel.rationalPoint (ArcData.endpoint 9 0) at he
  have hn := certified_rationalPoint_injective he
  exact (by decide +kernel : markerNumeratorD ≠ ArcData.endpoint 9 0) hn

theorem markerD_ne_arc9_right : markerD ≠ ArcGeometry.point 9 1 := by
  intro he
  change Coloured.Kernel.rationalPoint markerNumeratorD =
    Coloured.Kernel.rationalPoint (ArcData.endpoint 9 1) at he
  have hn := certified_rationalPoint_injective he
  exact (by decide +kernel : markerNumeratorD ≠ ArcData.endpoint 9 1) hn

/-- This is the missing colour atom.  originalTile membership is insufficient. -/
theorem markerD_mem_K7_iff_coloured_tile_zero :
    markerD ∈ Parents.K 7 ↔ markerD ∈ Coloured.tile 0 := by
  have h35 := markerD_mem_K35
  change markerD ∈ realize (Data.config (OccurrenceData.parentId 35)) at h35
  have hc35 : Data.config (OccurrenceData.parentId 35) = [(3,0),(2,rootAt 6)] := by
    decide +kernel
  rw [hc35] at h35
  have hshift : markerD - proj (rootAt 6) ∈ Coloured.tile 2 :=
    h35.2 (2,rootAt 6) (by simp)
  change markerD ∈ realize (Data.config (OccurrenceData.parentId 7)) ↔ _
  have hc7 : Data.config (OccurrenceData.parentId 7) = [(0,0),(2,rootAt 6)] := by
    decide +kernel
  rw [hc7]
  constructor
  · intro h
    simpa only [proj_zero,sub_zero] using h.2 (0,0) (by simp)
  · intro h
    refine ⟨Coloured.Kernel.rationalPoint_plane _,?_⟩
    intro z hz
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl
    · simpa only [proj_zero,sub_zero] using h
    · exact hshift

theorem markerD_mem_arc9_iff_coloured_tile_zero :
    markerD ∈ ArcGeometry.originalArc 9 ↔ markerD ∈ Coloured.tile 0 := by
  rw [← K7_inter_K35]
  simp only [Set.mem_inter_iff,markerD_mem_K35,and_true]
  exact markerD_mem_K7_iff_coloured_tile_zero

end RauzyN4.R148CompoundPointedConsistency
