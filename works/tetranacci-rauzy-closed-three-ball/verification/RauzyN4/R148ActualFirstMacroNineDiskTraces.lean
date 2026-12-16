import RauzyN4.R148ActualFirstMacroFiniteExclusions
import RauzyN4.R148ActualMacroClosedOpenContrast

/-! The ENTIRE first macro attachment to all EIGHT old predecessors is the
union of nine literal disk traces in the SAME ten-cell open region. Whole
disks have actual value-preserving homeomorphisms. No connectivity or
contractibility of their union, their open traces, or higher intersections
is inferred merely from that closed-disk decomposition. -/
noncomputable section
open Set Topology
namespace RauzyN4.R148ActualFirstMacroNineDiskTraces
open OriginalStopping AffineCylinderInteriors
open R148ActualRecursivePortRootIdentifications
open R148ActualMacroPredecessorNormalization R148ActualFirstMacroTripleWitness
open R148ActualFirstMacroOpenRetention R148ActualFirstMacroFourContacts
open R148FullReturnContactNormalization R148ActualFirstMacroCompleteContacts
open R148ActualFirstMacroFiniteExclusions R148DiskTraceContractions
open R148ActualRecursiveOpenPortPieceContractions
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

def branchFrame (q : Z4) : stablePlane ≃ₜ stablePlane := returnFrame q 0

@[simp] theorem branchFrame_apply (q : Z4) (x : stablePlane) :
    branchFrame q x = planeBranch q x := by
  change returnFrame q 0 x = planeBranch q x
  apply Subtype.ext
  rw [returnFrame_val]
  change proj q + proj (wordShift (word [0])) + (H^[1]) (x : R4) = proj q + H (x : R4)
  rw [show wordShift (word [0]) = 0 from by decide,proj_zero,add_zero,Function.iterate_one]

def diskRoot : Fin 9 → Fin 12 := ![4,2,11,9,7,10,10,9,9]

def diskFrame : Fin 9 → (stablePlane ≃ₜ stablePlane) :=
  ![wordHomeomorph (word firstMacroOld2),
    wordHomeomorph (word firstMacroOld3),
    wordHomeomorph (word (firstCutCell 4)),
    (branchFrame 0).trans (wordHomeomorph (word (firstCutCell 7))),
    (branchFrame 0).trans (wordHomeomorph (word (firstCutCell 8))),
    (branchFrame 0).trans (wordHomeomorph (word (firstCutCell 6))),
    (branchFrame (Coloured.Kernel.carryVector 29)).trans
      ((branchFrame 0).trans (wordHomeomorph (word (firstCutCell 7)))),
    (branchFrame intE0).trans (wordHomeomorph (word (firstCutCell 7))),
    (branchFrame 0).trans
      ((branchFrame intE0).trans (wordHomeomorph (word (firstCutCell 8))))]

def diskPiece (i : Fin 9) : Set stablePlane := diskFrame i '' planeRoot (diskRoot i)

/-- Exact whole original root-to-piece map, followed by the accepted root
closed-disk parametrization, not a symbolic label 'disk'. -/
def wholeDiskMap (i : Fin 9) : ↥ModelDisk ≃ₜ ↥(diskPiece i) :=
  ((R148RootBoundaryPunctureHomology.boundaryFixedModel (diskRoot i)).homeomorph.symm.trans
    (rootPlaneHomeomorph (diskRoot i))).trans
      ((diskFrame i).image (planeRoot (diskRoot i)))

theorem wholeDiskMap_value (i : Fin 9) (u : ↥ModelDisk) :
    (wholeDiskMap i u : stablePlane) =
      diskFrame i (rootPlaneHomeomorph (diskRoot i)
        ((R148RootBoundaryPunctureHomology.boundaryFixedModel (diskRoot i)).homeomorph.symm u)) := rfl

theorem diskPiece_isCompact (i : Fin 9) : IsCompact (diskPiece i) := by
  letI : CompactSpace ↥ModelDisk := isCompact_iff_compactSpace.mp
    (isCompact_closedBall (0 : ModelPlane) 1)
  have h := isCompact_range (continuous_subtype_val.comp (wholeDiskMap i).continuous)
  change IsCompact (range (fun u : ↥ModelDisk => (wholeDiskMap i u : stablePlane))) at h
  have hr : range (fun u : ↥ModelDisk => (wholeDiskMap i u : stablePlane)) = diskPiece i := by
    ext x
    constructor
    · rintro ⟨u,rfl⟩
      exact (wholeDiskMap i u).property
    · intro hx
      obtain ⟨u,hu⟩ := (wholeDiskMap i).surjective ⟨x,hx⟩
      exact ⟨u,congrArg Subtype.val hu⟩
  rwa [hr] at h

def diskTrace (i : Fin 9) : Set stablePlane := diskPiece i ∩ firstMacroU0

/-- All retained rim points occur in this actual trace domain. -/
def wholeTraceMap (i : Fin 9) :
    ↥(traceDomain (wholeDiskMap i) firstMacroU0) ≃ₜ ↥(diskTrace i) :=
  traceHomeomorph (wholeDiskMap i) firstMacroU0

theorem wholeTraceMap_value (i : Fin 9)
    (u : ↥(traceDomain (wholeDiskMap i) firstMacroU0)) :
    (wholeTraceMap i u : stablePlane) = (wholeDiskMap i (u : ↥ModelDisk) : stablePlane) := rfl

def contactAsDisks : Fin 2 → Fin 8 → Set stablePlane :=
  ![![diskPiece 0,{firstTiePoint},∅,∅,∅,diskPiece 3,diskPiece 4,∅],
    ![{firstTiePoint},diskPiece 1,diskPiece 2,{macroPoint5},diskPiece 5,
      diskPiece 6 ∪ diskPiece 7,diskPiece 8,{macroPoint9}]]

theorem whole_models_as_disks (n : Fin 2) (k : Fin 8) :
    wholeCrossModel n k = contactAsDisks n k := by
  fin_cases n <;> fin_cases k <;>
    simp [wholeCrossModel,contactAsDisks,diskPiece,diskFrame,diskRoot,
      Homeomorph.trans_apply,Set.image_image,branchFrame_apply,Set.image_union]

def firstMacroNewUnion : Set stablePlane :=
  ⋃ n : Fin 2, planeCell (firstCutCell (newIndex n))
def firstMacroOldUnion : Set stablePlane :=
  ⋃ k : Fin 8, planeCell (firstCutCell (oldIndex k))
def firstMacroClosedAttachment : Set stablePlane := firstMacroNewUnion ∩ firstMacroOldUnion
def firstMacroOpenAttachment : Set stablePlane := firstMacroClosedAttachment ∩ firstMacroU0

theorem closed_attachment_all_pairs :
    firstMacroClosedAttachment = ⋃ n : Fin 2, ⋃ k : Fin 8, wholeCrossModel n k := by
  ext x
  constructor
  · rintro ⟨hn,hk⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp hn
    obtain ⟨k,hk⟩ := mem_iUnion.mp hk
    exact mem_iUnion₂.mpr ⟨n,k,(all_sixteen_whole_contacts n k).subset ⟨hn,hk⟩⟩
  · intro hx
    obtain ⟨n,k,hx⟩ := mem_iUnion₂.mp hx
    have hp := (all_sixteen_whole_contacts n k).symm.subset hx
    exact ⟨mem_iUnion.mpr ⟨n,hp.1⟩,mem_iUnion.mpr ⟨k,hp.2⟩⟩

theorem finite_sixteen_union_nine (D : Fin 9 → Set stablePlane) (a b c : stablePlane) :
    (⋃ n : Fin 2, ⋃ k : Fin 8,
      ![![D 0,{a},∅,∅,∅,D 3,D 4,∅],
        ![{a},D 1,D 2,{b},D 5,D 6 ∪ D 7,D 8,{c}]] n k) =
      (⋃ i : Fin 9, D i) ∪ {a,b,c} := by
  ext x
  simp [Fin.exists_fin_succ,or_assoc,or_left_comm,or_comm]
  tauto

theorem closed_attachment_nine_disks_and_ties :
    firstMacroClosedAttachment = (⋃ i : Fin 9, diskPiece i) ∪ finiteMacroTies := by
  rw [closed_attachment_all_pairs]
  have hm : (fun n k => wholeCrossModel n k) = contactAsDisks := by
    funext n k
    exact whole_models_as_disks n k
  change (⋃ n, ⋃ k, (fun n k => wholeCrossModel n k) n k) = _
  rw [hm]
  exact finite_sixteen_union_nine diskPiece firstTiePoint macroPoint5 macroPoint9

/-- The complete first open macro contact to ALL eight actual old cells.
Every previously possible finite leftover has an omitted all-tail witness
and is excluded from this SAME U0. No connectivity conclusion is substituted. -/
theorem all_eight_old_open_attachment_eq_nine_disk_traces :
    firstMacroOpenAttachment = ⋃ i : Fin 9, diskTrace i := by
  rw [firstMacroOpenAttachment,closed_attachment_nine_disks_and_ties,
    union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp finiteMacroTies_disjoint_U0,
    union_empty,iUnion_inter]
  rfl

theorem mem_full_open_attachment_iff (x : stablePlane) :
    x ∈ firstMacroOpenAttachment ↔
      ∃ i : Fin 9, ∃ u : ↥ModelDisk,
        (wholeDiskMap i u : stablePlane) = x ∧ (wholeDiskMap i u : stablePlane) ∈ firstMacroU0 := by
  rw [all_eight_old_open_attachment_eq_nine_disk_traces]
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨u,hu⟩ := (wholeDiskMap i).surjective ⟨x,hi.1⟩
    have he := congrArg Subtype.val hu
    exact ⟨i,u,he,he.symm ▸ hi.2⟩
  · rintro ⟨i,u,he,hu⟩
    exact mem_iUnion.mpr ⟨i,he ▸ (wholeDiskMap i u).property,he ▸ hu⟩

theorem all_prefixed_open_attachments (stem : OriginalStopping.Blocks) :
    wordHomeomorph (word stem) '' firstMacroOpenAttachment =
      ⋃ i : Fin 9, (wordHomeomorph (word stem) '' diskPiece i) ∩
        (wordHomeomorph (word stem) '' firstMacroU0) := by
  rw [all_eight_old_open_attachment_eq_nine_disk_traces,Set.image_iUnion]
  congr 1
  funext i
  exact Set.image_inter (wordHomeomorph (word stem)).injective

end RauzyN4.R148ActualFirstMacroNineDiskTraces
