import RauzyN4.OriginalRootNoCutPoints
import RauzyN4.RootArcs
import RauzyN4.R148ActualBoundaryLocalH2
import RauzyN4.R148ActualPunctureH2
import RauzyN4.ConnectedReducedIntegerHomology

/-! Lower local integral homology of the actual whole boundary.

Every deleted original root is connected. Eleven of the already identified
complete root-pair arcs connect their union after any point deletion: each
arc has two different actual endpoints, so at least one survives. This is
connectedness of the entire actual deleted sets, not a graph approximation.
Local path connectedness of the boundary then gives actual punctured paths.
The genuine augmentation and pair long exact sequence give reduced H₀ and
local H₀/H₁ vanishing. The separate local H₃ result uses actual puncture H₂.
-/

noncomputable section
open Set Topology Relation CategoryTheory CategoryTheory.Limits
namespace RauzyN4.R148ActualBoundaryLocalLower
open BoundaryPunctureExhaustion R148BoundaryAbsoluteHomology
open R148ActualBoundaryLocalH2 R148ActualPunctureH2
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Parent indices selecting only genuine arc overlaps from `rootArcFamily`.
The older `rootParent` also uses singleton overlaps, which cannot be kept
without further argument after deleting an arbitrary point. -/
private def arcParent : Fin 11 → Fin 12 := ![0,0,0,1,0,1,2,2,3,5,6]
private def parentArc : Fin 11 → Fin 24 := ![0,1,2,5,3,6,7,8,11,15,17]

private theorem arcParent_lt : ∀ i : Fin 11, (arcParent i).val < i.val + 1 := by
  decide

private theorem parentArc_family : ∀ i : Fin 11,
    rootArcFamily (parentArc i) = ({arcParent i, i.succ} : Finset (Fin 12)) := by
  decide

/-- A complete original arc retains a real point after any deletion. -/
theorem actualRootArc_puncture_nonempty (i : Fin 24) (p : R4) :
    (rootJointSet (rootArcFamily i) \ {p}).Nonempty := by
  let a := rootArcHomeomorph i ReversingZipper.leftEnd
  let b := rootArcHomeomorph i ReversingZipper.rightEnd
  have hab : a.val ≠ b.val := by
    intro h
    have hends := (rootArcHomeomorph i).injective (Subtype.ext h)
    have h01 : (0 : ℝ) = 1 := congrArg Subtype.val hends
    exact zero_ne_one h01
  by_cases ha : a.val = p
  · refine ⟨b.val, b.property, ?_⟩
    intro hb
    exact hab (ha.trans hb.symm)
  · exact ⟨a.val, a.property, ha⟩

private theorem arcParent_punctured_meets (p : R4) (i : Fin 11) :
    ((rootContact (arcParent i) \ {p}) ∩ (rootContact i.succ \ {p})).Nonempty := by
  obtain ⟨x, hx, hxp⟩ := actualRootArc_puncture_nonempty (parentArc i) p
  rw [parentArc_family] at hx
  obtain ⟨h0, hp, hi⟩ := (rootJoint_pair_mem x (arcParent i) i.succ).mp hx
  exact ⟨x, ⟨⟨h0, hp⟩, hxp⟩, ⟨⟨h0, hi⟩, hxp⟩⟩

private theorem punctured_root_reachable_from_zero (p : R4) (r : Fin 12) :
    ReflTransGen
      (fun i j : Fin 12 => ((rootContact i \ {p}) ∩ (rootContact j \ {p})).Nonempty)
      0 r := by
  have hAll : ∀ n : ℕ, ∀ j : Fin 12, j.val = n →
      ReflTransGen
        (fun i k : Fin 12 => ((rootContact i \ {p}) ∩ (rootContact k \ {p})).Nonempty)
        0 j := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro j hj
      by_cases hz : j.val = 0
      · have hj0 : j = 0 := Fin.ext hz
        subst j
        exact .refl
      · let k : Fin 11 := ⟨j.val - 1, by have h := j.isLt; omega⟩
        have hjk : j = k.succ := by apply Fin.ext; dsimp [k]; omega
        have hlt : (arcParent k).val < n := by
          have hp := arcParent_lt k
          have he : k.val + 1 = n := by dsimp [k]; omega
          exact hp.trans_eq he
        have hp := ih (arcParent k).val hlt (arcParent k) rfl
        rw [hjk]
        exact hp.tail (arcParent_punctured_meets p k)
  exact hAll r.val r rfl

/-- The full original root union stays connected after deleting any point. -/
theorem actualRootUnion_puncture_isConnected (p : R4) :
    _root_.IsConnected (fullRootUnion \ {p}) := by
  have he : fullRootUnion \ {p} = ⋃ r : Fin 12, rootContact r \ {p} := by
    ext x
    simp only [fullRootUnion, mem_sdiff, mem_iUnion]
    aesop
  rw [he]
  apply _root_.IsConnected.iUnion_of_reflTransGen
    (fun r => Noncut.original_roots_no_cut_points r p)
  intro a b
  have ha := punctured_root_reachable_from_zero p a
  have hb := punctured_root_reachable_from_zero p b
  have ha' : ReflTransGen
      (fun i j : Fin 12 => ((rootContact i \ {p}) ∩ (rootContact j \ {p})).Nonempty)
      a 0 := by
    induction ha with
    | refl => exact .refl
    | @tail j k hjk hmeet ih =>
      exact ih.head (by simpa only [inter_comm] using hmeet)
  exact ha'.trans hb

/-- Equality of complete deleted sets through the original boundary embedding. -/
theorem boundaryVal_puncture_image (p : BoundarySpace) :
    boundaryVal '' puncture p = fullRootUnion \ {boundaryVal p} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← boundaryVal_range]
      exact ⟨x, mem_univ _, rfl⟩
    · intro he
      exact hx (boundaryVal_embedding.injective he)
  · rintro ⟨hy, hne⟩
    rw [← boundaryVal_range] at hy
    obtain ⟨x, _, rfl⟩ := hy
    exact ⟨x, (fun h => hne (congrArg boundaryVal h)), rfl⟩

theorem actualBoundaryPuncture_isConnected (p : BoundarySpace) :
    _root_.IsConnected (puncture p) := by
  have h := actualRootUnion_puncture_isConnected (boundaryVal p)
  rw [← boundaryVal_puncture_image p] at h
  refine ⟨?_, boundaryVal_embedding.isInducing.isPreconnected_image.mp h.isPreconnected⟩
  obtain ⟨_, x, hx, _⟩ := h.nonempty
  exact ⟨x, hx⟩

theorem actualBoundaryPuncture_isPathConnected (p : BoundarySpace) :
    IsPathConnected (puncture p) := by
  letI := boundarySpace_locallyPathConnectedSpace
  have hopen : IsOpen (puncture p) := isClosed_singleton.isOpen_compl
  exact hopen.isConnected_iff_isPathConnected.mp (actualBoundaryPuncture_isConnected p)

theorem actualBoundaryPuncture_pathConnectedSpace (p : BoundarySpace) :
    PathConnectedSpace (puncture p) :=
  isPathConnected_iff_pathConnectedSpace.mp (actualBoundaryPuncture_isPathConnected p)

/-- The actual terminal-map augmentation is invertible. -/
theorem actualPuncturePointAugmentation_isIso (p : BoundarySpace) :
    IsIso (IntegerHomology.pointAugmentation (TopCat.of (puncture p))) := by
  letI := actualBoundaryPuncture_pathConnectedSpace p
  exact IntegerHomology.pointAugmentation_isIso_of_pathConnected _

/-- Actual reduced integral zero homology is the augmentation kernel. -/
theorem actualPunctureReducedH0_isZero (p : BoundarySpace) :
    IsZero (IntegerHomology.reducedZero (TopCat.of (puncture p))) := by
  letI := actualPuncturePointAugmentation_isIso p
  exact isZero_kernel_of_mono (IntegerHomology.pointAugmentation (TopCat.of (puncture p)))

def actualPunctureH0Iso (p : BoundarySpace) :
    IntegerHomology.homology (TopCat.of (puncture p)) 0 ≅ IntegerHomology.coefficients := by
  letI := actualPuncturePointAugmentation_isIso p
  exact asIso (IntegerHomology.pointAugmentation (TopCat.of (puncture p)))

@[simp] theorem actualPunctureH0Iso_hom (p : BoundarySpace) :
    (actualPunctureH0Iso p).hom =
      IntegerHomology.pointAugmentation (TopCat.of (puncture p)) := rfl

/-- The original puncture inclusion, rather than an arbitrary H₀ isomorphism. -/
theorem actualPunctureH0Inclusion_isIso (p : BoundarySpace) :
    IsIso (IntegerHomology.homologyMap
      (IntegerHomology.inclusion (TopCat.of BoundarySpace) (puncture p)) 0) := by
  letI : PathConnectedSpace BoundarySpace :=
    pathConnectedSpace_iff_univ.mpr boundarySpace_univ_isPathConnected
  letI := IntegerHomology.pointAugmentation_isIso_of_pathConnected (TopCat.of BoundarySpace)
  letI := actualPuncturePointAugmentation_isIso p
  have he : IntegerHomology.homologyMap
      (IntegerHomology.inclusion (TopCat.of BoundarySpace) (puncture p)) 0 =
      IntegerHomology.pointAugmentation (TopCat.of (puncture p)) ≫
        inv (IntegerHomology.pointAugmentation (TopCat.of BoundarySpace)) := by
    apply (cancel_mono (IntegerHomology.pointAugmentation (TopCat.of BoundarySpace))).1
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      IntegerHomology.pointAugmentation_naturality]
  rw [he]
  infer_instance

/-- Degree zero of the actual singleton-complement pair. -/
theorem actualBoundaryLocalH0_isZero (p : BoundarySpace) :
    IsZero (BoundaryLocalHomology p 0) := by
  letI := actualPunctureH0Inclusion_isIso p
  have hs := IntegerHomology.pairSequence_shortExact (TopCat.of BoundarySpace) (puncture p)
  have hep : Epi (HomologicalComplex.homologyMap
      (IntegerHomology.pairSequence (TopCat.of BoundarySpace) (puncture p)).f 0) := by
    change Epi (IntegerHomology.homologyMap
      (IntegerHomology.inclusion (TopCat.of BoundarySpace) (puncture p)) 0)
    infer_instance
  exact (hs.exactAt_X₃ 0 hep (fun j hj => by simp at hj)).isZero_homology

/-- In degree one, global H₁=0 makes the actual connecting map monic;
invertibility of the actual puncture H₀ inclusion makes that map zero. -/
theorem actualBoundaryLocalH1_isZero (p : BoundarySpace) :
    IsZero (BoundaryLocalHomology p 1) := by
  have hs := IntegerHomology.pairSequence_shortExact (TopCat.of BoundarySpace) (puncture p)
  letI : Mono (IntegerHomology.connecting (TopCat.of BoundarySpace) (puncture p) 0) :=
    hs.mono_δ 1 0 (by simp) boundaryIntegerH1IsZero
  letI := actualPunctureH0Inclusion_isIso p
  apply IsZero.of_mono_eq_zero (IntegerHomology.connecting
    (TopCat.of BoundarySpace) (puncture p) 0)
  apply (cancel_mono (IntegerHomology.homologyMap
    (IntegerHomology.inclusion (TopCat.of BoundarySpace) (puncture p)) 0)).1
  rw [zero_comp]
  exact hs.δ_comp 1 0 (by simp)

/-- A further independent non-top degree: the adjacent actual puncture H₂
vanishes, so localization is epic from the already zero whole-boundary H₃. -/
theorem actualBoundaryLocalH3_isZero (p : BoundarySpace) :
    IsZero (BoundaryLocalHomology p 3) := by
  letI : Epi (boundaryLocalizationMap p 3) :=
    localizationMap_epi (TopCat.of BoundarySpace) (puncture p) 2 (actualPunctureH2_isZero p)
  exact IsZero.of_epi (boundaryLocalizationMap p 3)
    (boundaryIntegerHomologyIsZeroOfPositiveNeTwo 3 (by omega) (by omega))

end RauzyN4.R148ActualBoundaryLocalLower
