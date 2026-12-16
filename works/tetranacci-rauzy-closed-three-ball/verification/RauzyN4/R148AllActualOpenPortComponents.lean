import RauzyN4.R148ActualFirstReturnClassOpenComponents
import RauzyN4.R148ActualReturnDiskClassOpenPorts
import RauzyN4.R148ActualFiniteMixedOpenComponents
import RauzyN4.R148ActualEqualScaleOpenComponents
import RauzyN4.R148ActualRecursiveClassOpenPorts
import RauzyN4.R148ActualIndexTwoInterface
import RauzyN4.R148ActualFiveTraceBridges
import RauzyN4.R148ActualSecondMacroReturnOpenPorts
import RauzyN4.R148SecondReturnCarrierModels
import RauzyN4.R148MacroReturnContactModels
import Mathlib.Data.Finite.Sigma

/-!
All actual open stopping-pair components, and all actual predicate attachments.

The remaining single disks retain their intrinsic interiors in the union of
THEIR TWO whole cells. The D2 proof deliberately removes the larger recursive
parent cells from its support. The last four union models are covered by the
four COMPLETE first-return children of one original cell; actual integer
frames reduce each entire child contact to a proved class or a proved empty
set. Finite real component quotients, rather than combinatorial labels,
then pass through a genuine quotient-level surjection.

All 47 classes are covered before the final arbitrary-threshold dispatcher.
The full-predicate theorem derives its finite domain from StopsAt itself.
Neither theorem asserts ordinary predecessor pi1 surjectivity, uniform local
open-side loop vanishing, tameness, or either three-ball conclusion.
-/
noncomputable section
open Set Topology

namespace RauzyN4.R148AllActualOpenPortComponents
open OriginalStopping AffineCylinderInteriors Coloured.Common
open R148ActualMacroPredecessorNormalization R148ActualStoppingPairAdmissionBridge
open R148ActualRecursivePortAffine R148ActualRecursivePortRootIdentifications
open R148ActualRecursiveOpenDiskPorts R148ActualRecursiveOpenPortPieceContractions
open R148ActualFirstMacroNineDiskTraces R148ActualCofinalStoppingCores
open R148FullReturnContactNormalization R148ReturnColourSaturation
open R148SecondReturnCarrierModels R148MacroReturnContactModels
open R148ActualIndexTwoInterface R148ActualSecondMacroReturnOpenPorts
open R148RootBoundaryPunctureHomology R148DiskTraceContractions
open R148ActualEqualScaleOpenComponents R148ActualFiniteMixedOpenComponents
open R148ActualReturnDiskClassOpenPorts R148ActualFirstReturnClassOpenComponents
open R148ActualRecursiveClassOpenPorts

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000

private theorem finite_components_of_pathConnected (S : Set stablePlane)
    (hS : IsPathConnected S) : Finite (ZerothHomotopy ↥S) := by
  letI : PathConnectedSpace ↥S := isPathConnected_iff_pathConnectedSpace.mp hS
  infer_instance

private theorem finite_components_of_contractible (S : Set stablePlane)
    (hS : ContractibleSpace ↥S) : Finite (ZerothHomotopy ↥S) := by
  letI := hS
  infer_instance

private theorem finite_components_of_finite (S : Set stablePlane)
    (hS : S.Finite) : Finite (ZerothHomotopy ↥S) := by
  letI : Finite ↥S := hS.to_subtype
  exact Finite.of_surjective ZerothHomotopy.mk ZerothHomotopy.mk_surjective

/-- A finite sigma of REAL component quotients surjects onto the union's
component quotient. Members need not be connected, closed, open, or nonempty. -/
private theorem finite_union_components
    {X : Type*} [TopologicalSpace X] {ι : Type*} [Finite ι]
    (C : ι → Set X) (U : Set X)
    (hfinite : ∀ i, Finite (ZerothHomotopy ↥(C i)))
    (hcover : U = ⋃ i, C i) : Finite (ZerothHomotopy ↥U) := by
  classical
  have hsub (i : ι) : C i ⊆ U :=
    fun _ hx => hcover.symm.subset (mem_iUnion.mpr ⟨i, hx⟩)
  let inc (i : ι) : ↥(C i) → ↥U := fun x => ⟨x.val, hsub i x.property⟩
  have hinc (i : ι) : Continuous (inc i) := continuous_subtype_val.subtype_mk _
  let f (i : ι) : ZerothHomotopy ↥(C i) → ZerothHomotopy ↥U :=
    ZerothHomotopy.lift (fun x => ZerothHomotopy.mk (inc i x))
      (fun {x y} p => Quotient.sound ⟨p.map (hinc i)⟩)
  let g : (Σ i, ZerothHomotopy ↥(C i)) → ZerothHomotopy ↥U :=
    fun z => f z.1 z.2
  have hg : Function.Surjective g := by
    intro c
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective c
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.subset x.property)
    exact ⟨⟨i, ZerothHomotopy.mk ⟨x.val, hi⟩⟩, rfl⟩
  letI : ∀ i, Finite (ZerothHomotopy ↥(C i)) := hfinite
  exact Finite.of_surjective g hg

private theorem finite_connectedComponents_of_zeroth
    (S : Set stablePlane) [Finite (ZerothHomotopy ↥S)] :
    Finite (ConnectedComponents ↥S) :=
  Finite.of_surjective (ZerothHomotopy.toConnectedComponents (X := ↥S))
    (ZerothHomotopy.toConnectedComponents_surjective (X := ↥S))


private def zerothMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : ZerothHomotopy X → ZerothHomotopy Y :=
  ZerothHomotopy.lift (fun x => ZerothHomotopy.mk (e x))
    (fun {x y} p => Quotient.sound ⟨p.map e.continuous⟩)

private def zerothMapEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : ZerothHomotopy X ≃ ZerothHomotopy Y where
  toFun := zerothMap e
  invFun := zerothMap e.symm
  left_inv := by
    intro c
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective c
    change ZerothHomotopy.mk (e.symm (e x)) = ZerothHomotopy.mk x
    rw [e.symm_apply_apply]
  right_inv := by
    intro c
    obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective c
    change ZerothHomotopy.mk (e (e.symm y)) = ZerothHomotopy.mk y
    rw [e.apply_symm_apply]

private theorem finite_zeroth_of_homeomorph
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) [Finite (ZerothHomotopy X)] :
    Finite (ZerothHomotopy Y) := by
  exact Finite.of_injective (zerothMapEquiv e).symm
    (zerothMapEquiv e).symm.injective



private def wholePairTransport
    (referenceShort short : OriginalStopping.Blocks) : stablePlane ≃ₜ stablePlane :=
  (wordHomeomorph (word referenceShort)).symm.trans (wordHomeomorph (word short))

private theorem wholePairTransport_cells
    (referenceShort referenceLong short long : OriginalStopping.Blocks)
    (hreference : (word referenceShort).length ≤ (word referenceLong).length)
    (htarget : (word short).length ≤ (word long).length)
    (hgap : (word referenceLong).length - (word referenceShort).length =
      (word long).length - (word short).length)
    (hoff : normalizedOffset (word short) (word long) =
      normalizedOffset (word referenceShort) (word referenceLong)) :
    wholePairTransport referenceShort short '' planeCell referenceShort =
      planeCell short ∧
    wholePairTransport referenceShort short '' planeCell referenceLong =
      planeCell long := by
  have hn : normalizedCell short long = normalizedCell referenceShort referenceLong := by
    unfold normalizedCell
    rw [← hgap, hoff]
  constructor
  · rw [planeCell_eq_homeomorph_image referenceShort,
      planeCell_eq_homeomorph_image short, image_image]
    congr 1
    funext x
    simp [wholePairTransport]
  · rw [planeCell_eq_normalized_image referenceShort referenceLong hreference,
      planeCell_eq_normalized_image short long htarget, hn, image_image]
    congr 1
    funext x
    simp [wholePairTransport]



private theorem whole_pair_finite_components_transport
    (referenceShort referenceLong short long : OriginalStopping.Blocks)
    (hreference : (word referenceShort).length ≤ (word referenceLong).length)
    (htarget : (word short).length ≤ (word long).length)
    (hgap : (word referenceLong).length - (word referenceShort).length =
      (word long).length - (word short).length)
    (hoff : normalizedOffset (word short) (word long) =
      normalizedOffset (word referenceShort) (word referenceLong))
    (hprototype : ∀ (P : Set stablePlane),
      planeCell referenceShort ∪ planeCell referenceLong ⊆ P →
        Finite (ZerothHomotopy ↥((planeCell referenceShort ∩ planeCell referenceLong) ∩ interior P)))
    (P0 : Set stablePlane) (hpair : planeCell short ∪ planeCell long ⊆ P0) :
    Finite (ZerothHomotopy ↥((planeCell short ∩ planeCell long) ∩ interior P0)) ∧
    Finite (ConnectedComponents ↥((planeCell short ∩ planeCell long) ∩ interior P0)) := by
  let e := wholePairTransport referenceShort short
  obtain ⟨hshort, hlong⟩ := wholePairTransport_cells
    referenceShort referenceLong short long hreference htarget hgap hoff
  change e '' planeCell referenceShort = planeCell short at hshort
  change e '' planeCell referenceLong = planeCell long at hlong
  have hpull : planeCell referenceShort ∪ planeCell referenceLong ⊆ e ⁻¹' P0 := by
    intro x hx
    rcases hx with hx | hx
    · apply hpair
      left
      rw [← hshort]
      exact mem_image_of_mem e hx
    · apply hpair
      right
      rw [← hlong]
      exact mem_image_of_mem e hx
  have himage : e '' ((planeCell referenceShort ∩ planeCell referenceLong) ∩
      interior (e ⁻¹' P0)) = (planeCell short ∩ planeCell long) ∩ interior P0 := by
    rw [← e.preimage_interior, image_inter e.injective,
      image_inter e.injective, hshort, hlong, image_preimage_eq _ e.surjective]
  letI : Finite (ZerothHomotopy ↥((planeCell referenceShort ∩ planeCell referenceLong) ∩
      interior (e ⁻¹' P0))) := hprototype (e ⁻¹' P0) hpull
  have hp : Finite (ZerothHomotopy ↥((planeCell short ∩ planeCell long) ∩ interior P0)) := by
    rw [← himage]
    exact finite_zeroth_of_homeomorph (e.image _)
  letI := hp
  exact ⟨hp, Finite.of_surjective
    (ZerothHomotopy.toConnectedComponents (X := ↥((planeCell short ∩ planeCell long) ∩ interior P0)))
    (ZerothHomotopy.toConnectedComponents_surjective (X := ↥((planeCell short ∩ planeCell long) ∩ interior P0)))⟩



private def normalizedTile : Set stablePlane := planeTranslate 0

/- The only normalized support accepted by the four final theorems. -/
private def normalizedReturnSupport (q : Z4) : Set stablePlane :=
  normalizedTile ∪ returnFrame q 0 '' normalizedTile

private def branchSourceSupport (r : Fin 12) : Set stablePlane :=
  normalizedTile ∪ planeTranslate (rootAt r)

/- A common root disk map.  `e` is either `branchFrame 0` or the identity;
   no second, ad hoc branch homeomorph is introduced. -/
private def mappedRootCarrier (e : stablePlane ≃ₜ stablePlane) (r : Fin 12) :
    Set stablePlane := e '' planeRoot r

private def mappedRootDisk (e : stablePlane ≃ₜ stablePlane) (r : Fin 12) :
    ↥ModelDisk ≃ₜ ↥(mappedRootCarrier e r) :=
  (boundaryFixedModel r).homeomorph.symm.trans
    ((rootPlaneHomeomorph r).trans (e.image (planeRoot r)))

private theorem mappedRootDisk_value
    (e : stablePlane ≃ₜ stablePlane) (r : Fin 12) (u : ↥ModelDisk) :
    (mappedRootDisk e r u : stablePlane) =
      e (rootPointPlane r
        ((boundaryFixedModel r).homeomorph.symm u)) := rfl

private theorem image_interior_subset
    (e : stablePlane ≃ₜ stablePlane) {E P : Set stablePlane}
    {x : stablePlane} (hx : x ∈ interior E)
    (hEP : e '' E ⊆ P) : e x ∈ interior P := by
  have hp : e x ∈ e '' interior E := ⟨x, hx, rfl⟩
  rw [e.image_interior] at hp
  exact interior_mono hEP hp

private theorem mappedRootDisk_model_open_retained
    (e : stablePlane ≃ₜ stablePlane) (r : Fin 12)
    (N P0 : Set stablePlane)
    (hIntrinsic : ∀ x : rootContact r, x ∈ rootIntrinsicInterior r →
      rootPointPlane r x ∈ interior N)
    (hSupport : e '' N ⊆ P0) :
    modelOpenDisk ⊆
      traceDomain (mappedRootDisk e r) (interior P0) := by
  intro u hu
  change (mappedRootDisk e r u : stablePlane) ∈ interior P0
  rw [mappedRootDisk_value]
  have hx :
      ((boundaryFixedModel r).homeomorph.symm u : rootContact r) ∈
        rootIntrinsicInterior r := by
    change (rootBoundaryFaceHomeomorph r
      ((boundaryFixedModel r).homeomorph.symm u) : BoundarySpace) ∈
        interior (boundaryFace r)
    apply (boundaryFixedModel_mem_ball_iff r _).mp
    have hu' : (u : ModelPlane) ∈ Metric.ball (0 : ModelPlane) 1 := hu
    simpa only [Homeomorph.apply_symm_apply] using hu'
  exact image_interior_subset e (hIntrinsic _ hx) hSupport

private theorem mappedRootDisk_open_contractible
    (e : stablePlane ≃ₜ stablePlane) (r : Fin 12)
    (N P0 : Set stablePlane)
    (hIntrinsic : ∀ x : rootContact r, x ∈ rootIntrinsicInterior r →
      rootPointPlane r x ∈ interior N)
    (hSupport : e '' N ⊆ P0) :
    ContractibleSpace ↥(mappedRootCarrier e r ∩ interior P0) :=
  trace_contractible (mappedRootDisk e r) (interior P0)
    (mappedRootDisk_model_open_retained e r N P0 hIntrinsic hSupport)

private theorem refl_image (S : Set stablePlane) :
    (Homeomorph.refl stablePlane) '' S = S := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨x, hx, rfl⟩

/- The return-frame support is the retainedPair support for a right-zero root. -/

private theorem normalizedReturnSupport_root_eq_retainedPair (r : Fin 12) :
    normalizedReturnSupport (rootAt r) =
      retainedPair r ({0} : Finset Coloured.Colour) := by
  ext x
  simp [normalizedReturnSupport, normalizedTile, branchFrame_apply,
    retainedPair, returnFrame_tile, proj_on_a3 (rootAt_a3 r)]

/- `branchFrame` and `planeBranch` have the same set image, but the former is
   retained in the candidate so all branch proofs use the accepted API. -/

private theorem branchFrame_image_eq (q : Z4) (S : Set stablePlane) :
    branchFrame q '' S = planeBranch q '' S := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (branchFrame_apply q x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, branchFrame_apply q x⟩

/- H(root) whole support.  This keeps the raw suffix in the complete tile:
   H(T) stays in T, while H(translate(rootAt r,T)) is the carry-shifted
   complete tile. -/

private theorem branch_zero_translate_root_eq (r : Fin 12) :
    planeBranch 0 '' planeTranslate (rootAt r) =
      planeBranch (integerM (rootAt r)) '' planeTranslate 0 := by
  rw [← planeLatticeShift_tile (rootAt_a3 r), image_image]
  apply Set.image_congr
  intro z hz
  apply Subtype.ext
  change proj 0 + H (proj (rootAt r) + (z : R4)) =
    proj (integerM (rootAt r)) + H (z : R4)
  rw [proj_zero, zero_add, H_add, ← proj_integerM]

private theorem branch_zero_two_whole_support (r : Fin 12) :
    branchFrame 0 '' (branchSourceSupport r) ⊆
      normalizedReturnSupport (integerM (rootAt r)) := by
  have hmain :
      planeBranch 0 '' (branchSourceSupport r) ⊆
        planeTranslate 0 ∪
          planeBranch (integerM (rootAt r)) '' planeTranslate 0 := by
    change planeBranch 0 ''
        (planeTranslate 0 ∪ planeTranslate (rootAt r)) ⊆ _
    rw [image_union]
    refine union_subset ?_ ?_
    · have hH : planeBranch 0 '' planeTranslate 0 =
          planeDigitHomeomorph false '' planeTranslate 0 := by
        apply Set.image_congr
        intro z hz
        apply Subtype.ext
        change proj 0 + H (z : R4) = (0 : ℝ) • v + H (z : R4)
        rw [proj_zero, zero_smul]
      rw [hH]
      exact (planeDigit_image_tile false).trans subset_union_left
    · rw [branch_zero_translate_root_eq r]
      exact subset_union_right
  calc
    branchFrame 0 '' branchSourceSupport r =
        planeBranch 0 '' branchSourceSupport r :=
      branchFrame_image_eq 0 _
    _ ⊆ planeTranslate 0 ∪
        planeBranch (integerM (rootAt r)) '' planeTranslate 0 := hmain
    _ = normalizedReturnSupport (integerM (rootAt r)) := by
      unfold normalizedReturnSupport
      rw [← branchFrame_image_eq]
      rfl

private theorem branch_root_intrinsic_interior (r : Fin 12)
    (x : rootContact r) (hx : x ∈ rootIntrinsicInterior r) :
    rootPointPlane r x ∈ interior (branchSourceSupport r) := by
  simpa [branchSourceSupport, normalizedTile] using
    intrinsic_root_mem_pair_interior r x hx

private theorem normalized_return_open_contractible
    (c : Fin 37) (r : Fin 12) (e : stablePlane ≃ₜ stablePlane)
    (N P0 : Set stablePlane)
    (hWhole : returnOverlap c 0 = mappedRootCarrier e r)
    (hIntrinsic : ∀ x : rootContact r, x ∈ rootIntrinsicInterior r →
      rootPointPlane r x ∈ interior N)
    (hSupport : e '' N ⊆ P0) :
    ContractibleSpace ↥(returnOverlap c 0 ∩ interior P0) := by
  have h := mappedRootDisk_open_contractible e r N P0 hIntrinsic hSupport
  rw [hWhole]
  exact h

/- The only missing whole wrapper in the imported root/parent files is c=26;
   this is the complete four-colour elimination, retained as a private proof. -/

private theorem mixedOverlap26_eq_parent15 :
    mixedOverlap 26 = planeParent 15 := by
  rw [mixedOverlap_whole_coloured_cover]
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    fin_cases i <;> dsimp only at hi
    · change x ∈ planeParent 15
      rw [R148MacroReturnContactModels.planeParent_pair 15 0 26 0 (by decide)]
      exact hi
    · have hi' : x ∈ planePair 1 26 0 := hi
      rw [R148MacroReturnContactModels.planePair_empty 1 26 0 (by decide)] at hi'
      exact hi'.elim
    · have hi' : x ∈ planePair 2 26 0 := hi
      rw [R148MacroReturnContactModels.planePair_empty 2 26 0 (by decide)] at hi'
      exact hi'.elim
    · have hi' : x ∈ planePair 3 26 0 := hi
      rw [R148MacroReturnContactModels.planePair_empty 3 26 0 (by decide)] at hi'
      exact hi'.elim
  · intro hx
    apply mem_iUnion.mpr
    refine ⟨0, ?_⟩
    change x ∈ planeParent 15 at hx
    rw [R148MacroReturnContactModels.planeParent_pair 15 0 26 0 (by decide)] at hx
    exact hx

private theorem normalized_return19_whole :
    returnOverlap 19 0 = mappedRootCarrier (branchFrame 0) 6 := by
  rw [returnOverlap_zero, mixedOverlap19_eq_whole_root6_image]
  have hroot : R148ActualRecursivePortRootIdentifications.planeRoot 6 =
      RauzyN4.planeRoot 6 := by
    ext x
    rfl
  rw [hroot]
  simpa only [mappedRootCarrier] using
    (branchFrame_image_eq 0 (RauzyN4.planeRoot 6)).symm

private theorem normalized_return26_whole :
    returnOverlap 26 0 = mappedRootCarrier (branchFrame 0) 11 := by
  rw [returnOverlap_zero, mixedOverlap26_eq_parent15, parent15_whole_root11]
  simpa only [mappedRootCarrier] using
    (branchFrame_image_eq 0 (planeRoot 11)).symm

private theorem normalized_return28_whole :
    returnOverlap 28 0 = planeRoot 9 := by
  symm
  calc
    planeRoot 9 =
        ⋃ j ∈ ({0} : Finset Coloured.Colour), rootColourPiece 9 j :=
      whole_root_selected_colours 9 ({0} : Finset Coloured.Colour)
        R148ActualSecondMacroReturnOpenPorts.root9_right_colour_certificate
    _ = rootColourPiece 9 0 := by simp
    _ = returnOverlap 28 0 :=
      rootColourPiece_eq_returnOverlap 9 28 (by decide) 0

private theorem normalized_return32_whole :
    returnOverlap 32 0 = planeRoot 10 :=
  root10_zero_return_whole

private theorem normalized_return28_whole_id :
    returnOverlap 28 0 = mappedRootCarrier (Homeomorph.refl stablePlane) 9 := by
  calc
    returnOverlap 28 0 = planeRoot 9 := normalized_return28_whole
    _ = mappedRootCarrier (Homeomorph.refl stablePlane) 9 :=
      by simpa only [mappedRootCarrier] using (refl_image (planeRoot 9)).symm

private theorem normalized_return32_whole_id :
    returnOverlap 32 0 = mappedRootCarrier (Homeomorph.refl stablePlane) 10 := by
  calc
    returnOverlap 32 0 = planeRoot 10 := normalized_return32_whole
    _ = mappedRootCarrier (Homeomorph.refl stablePlane) 10 :=
      by simpa only [mappedRootCarrier] using (refl_image (planeRoot 10)).symm

/- The four requested normalized open traces.  Their only ambient premise is
   `normalizedReturnSupport (carryVector c) ⊆ P0`. -/

private theorem normalized_return19_open_contractible
    (P0 : Set stablePlane)
    (hP : normalizedReturnSupport (Coloured.Kernel.carryVector 19) ⊆ P0) :
    ContractibleSpace ↥(returnOverlap 19 0 ∩ interior P0) := by
  have hc : Coloured.Kernel.carryVector 19 = integerM (rootAt 6) := by decide
  have hP' := hP
  rw [hc] at hP'
  have hSupport : branchFrame 0 '' branchSourceSupport 6 ⊆ P0 :=
    (branch_zero_two_whole_support 6).trans hP'
  exact normalized_return_open_contractible 19 6 (branchFrame 0)
    (branchSourceSupport 6) P0 normalized_return19_whole
    (fun x hx => branch_root_intrinsic_interior 6 x hx) hSupport

private theorem normalized_return26_open_contractible
    (P0 : Set stablePlane)
    (hP : normalizedReturnSupport (Coloured.Kernel.carryVector 26) ⊆ P0) :
    ContractibleSpace ↥(returnOverlap 26 0 ∩ interior P0) := by
  have hc : Coloured.Kernel.carryVector 26 = integerM (rootAt 11) := by decide
  have hP' := hP
  rw [hc] at hP'
  have hSupport : branchFrame 0 '' branchSourceSupport 11 ⊆ P0 :=
    (branch_zero_two_whole_support 11).trans hP'
  exact normalized_return_open_contractible 26 11 (branchFrame 0)
    (branchSourceSupport 11) P0 normalized_return26_whole
    (fun x hx => branch_root_intrinsic_interior 11 x hx) hSupport

private theorem normalized_return28_open_contractible
    (P0 : Set stablePlane)
    (hP : normalizedReturnSupport (Coloured.Kernel.carryVector 28) ⊆ P0) :
    ContractibleSpace ↥(returnOverlap 28 0 ∩ interior P0) := by
  have hc : Coloured.Kernel.carryVector 28 = rootAt 9 := by decide
  have hIntrinsic : ∀ x : rootContact 9,
      x ∈ rootIntrinsicInterior 9 →
        rootPointPlane 9 x ∈
          interior (normalizedReturnSupport (Coloured.Kernel.carryVector 28)) := by
    intro x hx
    rw [hc, normalizedReturnSupport_root_eq_retainedPair]
    exact intrinsic_root_retainedPair_interior 9
      ({0} : Finset Coloured.Colour)
      R148ActualSecondMacroReturnOpenPorts.root9_right_colour_certificate x hx
  have hSupport : (Homeomorph.refl stablePlane) ''
      normalizedReturnSupport (Coloured.Kernel.carryVector 28) ⊆ P0 := by
    rw [refl_image]
    exact hP
  exact normalized_return_open_contractible 28 9
    (Homeomorph.refl stablePlane)
    (normalizedReturnSupport (Coloured.Kernel.carryVector 28)) P0
    normalized_return28_whole_id hIntrinsic hSupport

private theorem normalized_return32_open_contractible
    (P0 : Set stablePlane)
    (hP : normalizedReturnSupport (Coloured.Kernel.carryVector 32) ⊆ P0) :
    ContractibleSpace ↥(returnOverlap 32 0 ∩ interior P0) := by
  have hc : Coloured.Kernel.carryVector 32 = rootAt 10 := by decide
  have hIntrinsic : ∀ x : rootContact 10,
      x ∈ rootIntrinsicInterior 10 →
        rootPointPlane 10 x ∈
          interior (normalizedReturnSupport (Coloured.Kernel.carryVector 32)) := by
    intro x hx
    rw [hc, normalizedReturnSupport_root_eq_retainedPair]
    exact intrinsic_root_retainedPair_interior 10
      ({0} : Finset Coloured.Colour)
      (R148ActualFiveTraceBridges.all_excluded_colours.2 2) x hx
  have hSupport : (Homeomorph.refl stablePlane) ''
      normalizedReturnSupport (Coloured.Kernel.carryVector 32) ⊆ P0 := by
    rw [refl_image]
    exact hP
  exact normalized_return_open_contractible 32 10
    (Homeomorph.refl stablePlane)
    (normalizedReturnSupport (Coloured.Kernel.carryVector 32)) P0
    normalized_return32_whole_id hIntrinsic hSupport



private def remainingRootModel : Fin 4 → Fin 28 := ![1,4,11,13]
private def remainingRootCarry : Fin 4 → Fin 37 := ![19,26,28,32]

private theorem remaining_root_frame_binding (i : Fin 4) :
    modelGap (.inr (remainingRootModel i)) = (word [0]).length ∧
    modelOffset (.inr (remainingRootModel i)) =
      Coloured.Kernel.carryVector (remainingRootCarry i) + wordShift (word [0]) := by
  fin_cases i <;> decide +kernel

private theorem remaining_normalized_root_contractible (i : Fin 4)
    (P0 : Set stablePlane)
    (hP : normalizedReturnSupport (Coloured.Kernel.carryVector (remainingRootCarry i)) ⊆ P0) :
    ContractibleSpace ↥(returnOverlap (remainingRootCarry i) 0 ∩ interior P0) := by
  fin_cases i
  · exact normalized_return19_open_contractible P0 hP
  · exact normalized_return26_open_contractible P0 hP
  · exact normalized_return28_open_contractible P0 hP
  · exact normalized_return32_open_contractible P0 hP

/-- Both complete cells and the target open region move under the same map. -/
private theorem remaining_root_actual_components_finite
    (i : Fin 4) (short long : OriginalStopping.Blocks)
    (hlen : (word short).length ≤ (word long).length)
    (hgap : modelGap (.inr (remainingRootModel i)) =
      (word long).length - (word short).length)
    (hoff : normalizedOffset (word short) (word long) =
      modelOffset (.inr (remainingRootModel i)))
    (P0 : Set stablePlane) (hpair : planeCell short ∪ planeCell long ⊆ P0) :
    Finite (ZerothHomotopy ↥((planeCell short ∩ planeCell long) ∩ interior P0)) := by
  obtain ⟨hg, ho⟩ := remaining_root_frame_binding i
  have hl : (word long).length = (word short).length + (word [0]).length := by
    have hd := hgap.symm.trans hg
    omega
  have hs := normalizedOffset_spec (word short) (word long)
  rw [hoff, ho] at hs
  let e := wordHomeomorph (word short)
  have hpull : normalizedReturnSupport
      (Coloured.Kernel.carryVector (remainingRootCarry i)) ⊆ e ⁻¹' P0 := by
    intro x hx
    rcases hx with hx | ⟨y, hy, rfl⟩
    · apply hpair
      left
      rw [planeCell_eq_homeomorph_image]
      exact ⟨x, hx, rfl⟩
    · apply hpair
      right
      rw [planeCell_eq_homeomorph_image]
      exact ⟨y, hy, word_return_frame (word short) (word long)
        (Coloured.Kernel.carryVector (remainingRootCarry i)) 0 hl hs y⟩
  have hwhole : e '' returnOverlap (remainingRootCarry i) 0 =
      planeCell short ∩ planeCell long :=
    (whole_return_contact short long (remainingRootCarry i) 0 hl hs).symm
  have himage : e '' (returnOverlap (remainingRootCarry i) 0 ∩
      interior (e ⁻¹' P0)) = (planeCell short ∩ planeCell long) ∩ interior P0 := by
    rw [← e.preimage_interior, image_inter e.injective, hwhole,
      image_preimage_eq _ e.surjective]
  letI := remaining_normalized_root_contractible i (e ⁻¹' P0) hpull
  rw [← himage]
  exact finite_zeroth_of_homeomorph (e.image _)


private theorem shifted_zero_point_representation (r : Fin 12) (y : stablePlane)
    (hy : (y : R4) - latticeVec (rootAt r) ∈ Coloured.tile 0) :
    ∃ z : stablePlane, z ∈ planeTranslate 0 ∧
      y = planeLatticeShift (rootAt r) (planeBranch 0 z) := by
  obtain ⟨z, hz, he⟩ := hy
  let zp : stablePlane := ⟨z, originalTile_subset_plane hz⟩
  refine ⟨zp, ?_, ?_⟩
  · simpa only [planeTranslate, translatedTile_zero, mem_setOf_eq] using hz
  · apply Subtype.ext
    change (y : R4) = proj (rootAt r) + (proj 0 + H z)
    rw [proj_zero, zero_add, proj_on_a3 (rootAt_a3 r)]
    change H z = (y : R4) - latticeVec (rootAt r) at he
    rw [he]
    abel

/-- The accepted D2 neighbourhood proof is sharpened to D2's own two
complete cells. The larger recursive parents A and B are not used. -/
private theorem d2_zero_neighbour_two_whole_support :
    wordHomeomorph (word b0110Blocks) '' rootZeroNeighbour 10 ⊆
      planeCell a0Blocks ∪ planeCell b0110Blocks := by
  rintro y ⟨x, hx, rfl⟩
  rcases hx with hx | hx
  · right
    rw [planeCell_eq_homeomorph_image]
    exact ⟨x, hx, rfl⟩
  · obtain ⟨z, hz, rfl⟩ := shifted_zero_point_representation 10 x hx
    rw [b0110_shifted_root10_zero_frame]
    have hz1 : wordHomeomorph (word [1]) z ∈ planeTranslate 0 :=
      planeCylinder_subset_tile _ ((wordHomeomorph_image_tile _).subset ⟨z, hz, rfl⟩)
    left
    rw [planeCell_eq_homeomorph_image]
    exact ⟨wordHomeomorph (word [1]) z, hz1, rfl⟩

private theorem d2_whole_pair_open_contractible
    (P0 : Set stablePlane)
    (hP : planeCell a0Blocks ∪ planeCell b0110Blocks ⊆ P0) :
    ContractibleSpace ↥((planeCell a0Blocks ∩ planeCell b0110Blocks) ∩ interior P0) := by
  change ContractibleSpace ↥(D2 ∩ interior P0)
  rw [D2_eq_whole_root10_image]
  exact mappedRootDisk_open_contractible
    (wordHomeomorph (word b0110Blocks)) 10 (rootZeroNeighbour 10) P0
    (fun x hx => by
      have hp : rootPointPlane 10 x ∈ rootZeroRegion 10 :=
        ⟨intrinsic_root_mem_pairExclusiveRegion 10 x hx,
          root10_shift_avoids_nonzeroColours x⟩
      exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
        ((rootZeroRegion_isOpen 10).mem_nhds hp)
        (rootZeroRegion_subset_zeroNeighbour 10)))
    (d2_zero_neighbour_two_whole_support.trans hP)

private theorem branch_root10_actual_components_finite
    (short long : OriginalStopping.Blocks)
    (hlen : (word short).length ≤ (word long).length)
    (hgap : modelGap (.inr (8 : Fin 28)) =
      (word long).length - (word short).length)
    (hoff : normalizedOffset (word short) (word long) = modelOffset (.inr (8 : Fin 28)))
    (P0 : Set stablePlane) (hpair : planeCell short ∪ planeCell long ⊆ P0) :
    Finite (ZerothHomotopy ↥((planeCell short ∩ planeCell long) ∩ interior P0)) := by
  have hg : (word b0110Blocks).length - (word a0Blocks).length =
      modelGap (.inr (8 : Fin 28)) := by decide +kernel
  have ho : normalizedOffset (word a0Blocks) (word b0110Blocks) =
      modelOffset (.inr (8 : Fin 28)) := by decide +kernel
  exact (whole_pair_finite_components_transport a0Blocks b0110Blocks short long
    (by decide +kernel) hlen (hg.trans hgap) (hoff.trans ho.symm)
    (fun P hP => finite_components_of_contractible _
      (d2_whole_pair_open_contractible P hP)) P0 hpair).1


private def unionModel : Fin 4 → Fin 28 := ![10,17,25,26]

private def referenceShort : Fin 4 → OriginalStopping.Blocks :=
  ![[0,0,0,0],[0],[0],[3,0]]

private def referenceLong : Fin 4 → OriginalStopping.Blocks :=
  ![[2,1],[2],[3],[0,0,0,0,3]]

private def child (i : Fin 4) (j : Coloured.Colour) : OriginalStopping.Blocks :=
  referenceShort i ++ [j]

/-- Ties are deliberately oriented with the refined child first. -/
private def childIsShort : Fin 4 → Coloured.Colour → Bool :=
  ![![true,false,false,false],![true,true,false,false],
    ![true,true,true,false],![true,true,true,false]]

private def branchShort (i : Fin 4) (j : Coloured.Colour) : OriginalStopping.Blocks :=
  if childIsShort i j then child i j else referenceLong i

private def branchLong (i : Fin 4) (j : Coloured.Colour) : OriginalStopping.Blocks :=
  if childIsShort i j then referenceLong i else child i j

private def branchGap : Fin 4 → Coloured.Colour → ℕ :=
  ![![0,1,2,3],![1,0,1,2],![2,1,0,1],![2,1,0,1]]

private def branchOffset : Fin 4 → Coloured.Colour → Z4 :=
  ![![![0,-1,1,1],![0,1,-1,0],![1,1,-1,0],![2,2,-1,0]],
    ![![0,0,1,0],![0,1,-1,0],![0,-1,1,1],![1,-1,1,1]],
    ![![1,0,1,0],![0,1,-1,1],![1,-1,0,0],![-1,1,0,1]],
    ![![1,1,-1,1],![1,-1,0,1],![-1,0,0,2],![1,0,0,-1]]]

/-- `none` means the complete integer frame matches no one of the 47 models.
It is turned into a whole empty-set theorem below, not used as an axiom. -/
private def branchModel : Fin 4 → Coloured.Colour → Option ModelId :=
  ![![some (.inl 7),some (.inr 6),some (.inr 21),none],
    ![some (.inr 2),some (.inl 12),some (.inr 0),none],
    ![some (.inr 18),some (.inr 3),some (.inl 15),none],
    ![some (.inr 19),some (.inr 8),none,some (.inr 14)]]

/-- Every branch in one row has this common complete stopping threshold. -/
private def branchLevel : Fin 4 → ℕ := ![5,2,2,6]

private theorem reference_frame_binding (i : Fin 4) :
    (word (referenceShort i)).length ≤ (word (referenceLong i)).length ∧
    modelGap (.inr (unionModel i)) =
      (word (referenceLong i)).length - (word (referenceShort i)).length ∧
    normalizedOffset (word (referenceShort i)) (word (referenceLong i)) =
      modelOffset (.inr (unionModel i)) := by
  fin_cases i <;> decide +kernel

private theorem branch_frame_arithmetic (i : Fin 4) (j : Coloured.Colour) :
    (word (branchShort i j)).length ≤ (word (branchLong i j)).length ∧
    (word (branchLong i j)).length - (word (branchShort i j)).length = branchGap i j ∧
    normalizedOffset (word (branchShort i j)) (word (branchLong i j)) = branchOffset i j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem branch_stopsAt_common_level (i : Fin 4) (j : Coloured.Colour) :
    StopsAt (branchLevel i) (branchShort i j) ∧
    StopsAt (branchLevel i) (branchLong i j) := by
  fin_cases i <;> fin_cases j <;> constructor
  all_goals
    refine ⟨by decide +kernel,by decide +kernel,?_⟩
    intro _
    decide +kernel

/-- A finite exhaustive integer exclusion, keeping all four native coordinates. -/
private theorem empty_branch_frame_exclusion (i : Fin 4) (j : Coloured.Colour) :
    branchModel i j = none →
      ∀ m : ModelId, ¬(modelGap m = branchGap i j ∧ modelOffset m = branchOffset i j) := by
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- Actual whole emptiness follows from FQ's complete nonempty-pair classification.
It does not follow from a graph label or a finite point query. -/
private theorem unrepresented_branch_whole_empty (i : Fin 4) (j : Coloured.Colour)
    (hm : branchModel i j = none) :
    planeCell (branchShort i j) ∩ planeCell (branchLong i j) = ∅ := by
  have hq : 0 < branchLevel i := by fin_cases i <;> decide +kernel
  obtain ⟨hs,hl⟩ := branch_stopsAt_common_level i j
  have ha := branch_frame_arithmetic i j
  rcases ordered_stopping_pair_whole_classification hq (branchShort i j) (branchLong i j)
    hs hl ha.1 with he | ⟨m,hgap,hoff,_⟩
  · exact he
  · exact False.elim ((empty_branch_frame_exclusion i j hm m)
      ⟨hgap.trans ha.2.1,hoff.symm.trans ha.2.2⟩)

private theorem branch_pair_intersection_eq (i : Fin 4) (j : Coloured.Colour) :
    planeCell (branchShort i j) ∩ planeCell (branchLong i j) =
      planeCell (child i j) ∩ planeCell (referenceLong i) := by
  by_cases h : childIsShort i j = true
  · rw [branchShort,branchLong,if_pos h,if_pos h]
  · rw [branchShort,branchLong,if_neg h,if_neg h]
    exact inter_comm _ _

private theorem branch_pair_union_eq (i : Fin 4) (j : Coloured.Colour) :
    planeCell (branchShort i j) ∪ planeCell (branchLong i j) =
      planeCell (child i j) ∪ planeCell (referenceLong i) := by
  by_cases h : childIsShort i j = true
  · rw [branchShort,branchLong,if_pos h,if_pos h]
  · rw [branchShort,branchLong,if_neg h,if_neg h]
    exact union_comm _ _

private theorem branch_whole_pair_support (i : Fin 4) (j : Coloured.Colour) :
    planeCell (branchShort i j) ∪ planeCell (branchLong i j) ⊆
      planeCell (referenceShort i) ∪ planeCell (referenceLong i) := by
  rw [branch_pair_union_eq]
  exact union_subset_union (planeCell_append_subset (referenceShort i) [j]) Subset.rfl

private theorem prototype_open_pair_four_child_cover (i : Fin 4) (P0 : Set stablePlane) :
    (planeCell (referenceShort i) ∩ planeCell (referenceLong i)) ∩ interior P0 =
      ⋃ j : Coloured.Colour,
        (planeCell (branchShort i j) ∩ planeCell (branchLong i j)) ∩ interior P0 := by
  rw [R148ActualRecursivePortDecomposition.complete_children_cover (referenceShort i),Set.iUnion_inter,Set.iUnion_inter]
  congr 1
  funext j
  rw [branch_pair_intersection_eq]
  rfl


private theorem finite_components_of_empty_pair
    (b c : OriginalStopping.Blocks) (P0 : Set stablePlane)
    (h : planeCell b ∩ planeCell c = ∅) :
    Finite (ZerothHomotopy ↥((planeCell b ∩ planeCell c) ∩ interior P0)) := by
  rw [h, empty_inter]
  exact finite_components_of_finite _ Set.finite_empty

private theorem child_open_components_finite (i : Fin 4) (j : Coloured.Colour)
    (P0 : Set stablePlane)
    (hP : planeCell (referenceShort i) ∪ planeCell (referenceLong i) ⊆ P0) :
    Finite (ZerothHomotopy ↥((planeCell (branchShort i j) ∩
      planeCell (branchLong i j)) ∩ interior P0)) := by
  have hp := (branch_whole_pair_support i j).trans hP
  fin_cases i <;> fin_cases j
  · exact all_threshold_equal_scale_open_pair_path_components_finite
      5 (branchShort 0 0) (branchLong 0 0)
      (branch_stopsAt_common_level 0 0).1 (branch_stopsAt_common_level 0 0).2
      (by decide +kernel) P0 hp
  · exact (actual_first_return_class_open_components_finite 1 (branchShort 0 1) (branchLong 0 1)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) P0 hp).1
  · exact (actual_first_return_class_open_components_finite 5 (branchShort 0 2) (branchLong 0 2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) P0 hp).1
  · exact finite_components_of_empty_pair _ _ P0
      (unrepresented_branch_whole_empty 0 3 (by decide +kernel))
  · exact finite_components_of_contractible _
      (actual_return_disk_class_open_overlap_contractible 0 (branchShort 1 0) (branchLong 1 0)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) P0 hp)
  · exact all_threshold_equal_scale_open_pair_path_components_finite
      2 (branchShort 1 1) (branchLong 1 1)
      (branch_stopsAt_common_level 1 1).1 (branch_stopsAt_common_level 1 1).2
      (by decide +kernel) P0 hp
  · exact (actual_finite_mixed_class_open_components_finite (branchShort 1 2) (branchLong 1 2) 0
      (by decide +kernel) (by decide +kernel) (by decide +kernel) P0).1
  · exact finite_components_of_empty_pair _ _ P0
      (unrepresented_branch_whole_empty 1 3 (by decide +kernel))
  · exact finite_components_of_contractible _
      (actual_return_disk_class_open_overlap_contractible 2 (branchShort 2 0) (branchLong 2 0)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) P0 hp)
  · exact (actual_finite_mixed_class_open_components_finite (branchShort 2 1) (branchLong 2 1) 1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) P0).1
  · exact all_threshold_equal_scale_open_pair_path_components_finite
      2 (branchShort 2 2) (branchLong 2 2)
      (branch_stopsAt_common_level 2 2).1 (branch_stopsAt_common_level 2 2).2
      (by decide +kernel) P0 hp
  · exact finite_components_of_empty_pair _ _ P0
      (unrepresented_branch_whole_empty 2 3 (by decide +kernel))
  · exact finite_components_of_contractible _
      (actual_return_disk_class_open_overlap_contractible 3 (branchShort 3 0) (branchLong 3 0)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) P0 hp)
  · exact branch_root10_actual_components_finite (branchShort 3 1) (branchLong 3 1)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) P0 hp
  · exact finite_components_of_empty_pair _ _ P0
      (unrepresented_branch_whole_empty 3 2 (by decide +kernel))
  · exact (actual_first_return_class_open_components_finite 3 (branchShort 3 3) (branchLong 3 3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) P0 hp).1

private theorem union_prototype_components_finite (i : Fin 4) (P0 : Set stablePlane)
    (hP : planeCell (referenceShort i) ∪ planeCell (referenceLong i) ⊆ P0) :
    Finite (ZerothHomotopy ↥((planeCell (referenceShort i) ∩
      planeCell (referenceLong i)) ∩ interior P0)) :=
  finite_union_components
    (fun j : Coloured.Colour =>
      (planeCell (branchShort i j) ∩ planeCell (branchLong i j)) ∩ interior P0)
    _ (fun j => child_open_components_finite i j P0 hP)
    (prototype_open_pair_four_child_cover i P0)

private theorem remaining_union_actual_components_finite
    (i : Fin 4) (short long : OriginalStopping.Blocks)
    (hlen : (word short).length ≤ (word long).length)
    (hgap : modelGap (.inr (unionModel i)) =
      (word long).length - (word short).length)
    (hoff : normalizedOffset (word short) (word long) = modelOffset (.inr (unionModel i)))
    (P0 : Set stablePlane) (hpair : planeCell short ∪ planeCell long ⊆ P0) :
    Finite (ZerothHomotopy ↥((planeCell short ∩ planeCell long) ∩ interior P0)) := by
  obtain ⟨hl, hg, ho⟩ := reference_frame_binding i
  exact (whole_pair_finite_components_transport (referenceShort i) (referenceLong i)
    short long hl hlen (hg.symm.trans hgap) (hoff.trans ho.symm)
    (fun P hP => union_prototype_components_finite i P hP) P0 hpair).1


/-- Exhaustive 28-row geometry. Every branch consumes an actual whole-pair
open trace theorem or a complete four-child cover, never a graph component count. -/
private theorem all_mixed_open_components_finite
    (k : Fin 28) (short long : OriginalStopping.Blocks)
    (hlen : (word short).length ≤ (word long).length)
    (hgap : modelGap (.inr k) = (word long).length - (word short).length)
    (hoff : normalizedOffset (word short) (word long) = modelOffset (.inr k))
    (P0 : Set stablePlane) (hpair : planeCell short ∪ planeCell long ⊆ P0) :
    Finite (ZerothHomotopy ↥((planeCell short ∩ planeCell long) ∩ interior P0)) := by
  fin_cases k
  · exact (actual_finite_mixed_class_open_components_finite short long 0 hlen hgap hoff P0).1
  · exact remaining_root_actual_components_finite 0 short long hlen hgap hoff P0 hpair
  · exact finite_components_of_contractible _
      (actual_return_disk_class_open_overlap_contractible 0 short long hlen hgap hoff P0 hpair)
  · exact (actual_finite_mixed_class_open_components_finite short long 1 hlen hgap hoff P0).1
  · exact remaining_root_actual_components_finite 1 short long hlen hgap hoff P0 hpair
  · exact (actual_first_return_class_open_components_finite 0 short long hlen hgap hoff P0 hpair).1
  · exact (actual_first_return_class_open_components_finite 1 short long hlen hgap hoff P0 hpair).1
  · exact (actual_first_return_class_open_components_finite 2 short long hlen hgap hoff P0 hpair).1
  · exact branch_root10_actual_components_finite short long hlen hgap hoff P0 hpair
  · exact finite_components_of_contractible _
      (actual_return_disk_class_open_overlap_contractible 1 short long hlen hgap hoff P0 hpair)
  · exact remaining_union_actual_components_finite 0 short long hlen hgap hoff P0 hpair
  · exact remaining_root_actual_components_finite 2 short long hlen hgap hoff P0 hpair
  · exact (actual_finite_mixed_class_open_components_finite short long 2 hlen hgap hoff P0).1
  · exact remaining_root_actual_components_finite 3 short long hlen hgap hoff P0 hpair
  · exact (actual_first_return_class_open_components_finite 3 short long hlen hgap hoff P0 hpair).1
  · exact (actual_finite_mixed_class_open_components_finite short long 3 hlen hgap hoff P0).1
  · exact (actual_finite_mixed_class_open_components_finite short long 4 hlen hgap hoff P0).1
  · exact remaining_union_actual_components_finite 1 short long hlen hgap hoff P0 hpair
  · exact finite_components_of_contractible _
      (actual_return_disk_class_open_overlap_contractible 2 short long hlen hgap hoff P0 hpair)
  · exact finite_components_of_contractible _
      (actual_return_disk_class_open_overlap_contractible 3 short long hlen hgap hoff P0 hpair)
  · exact (actual_first_return_class_open_components_finite 4 short long hlen hgap hoff P0 hpair).1
  · exact (actual_first_return_class_open_components_finite 5 short long hlen hgap hoff P0 hpair).1
  · exact finite_components_of_pathConnected _
      (actual_recursive_class_open_overlap_isPathConnected short long hlen hgap hoff P0 hpair)
  · exact (actual_finite_mixed_class_open_components_finite short long 5 hlen hgap hoff P0).1
  · exact (actual_finite_mixed_class_open_components_finite short long 6 hlen hgap hoff P0).1
  · exact remaining_union_actual_components_finite 2 short long hlen hgap hoff P0 hpair
  · exact remaining_union_actual_components_finite 3 short long hlen hgap hoff P0 hpair
  · exact (actual_finite_mixed_class_open_components_finite short long 7 hlen hgap hoff P0).1


private theorem classified_actual_open_components_finite
    (q : ℕ) (short long : OriginalStopping.Blocks) (hs : StopsAt q short) (hl : StopsAt q long)
    (m : ModelId) (hlen : (word short).length ≤ (word long).length)
    (hgap : modelGap m = (word long).length - (word short).length)
    (hoff : normalizedOffset (word short) (word long) = modelOffset m)
    (P0 : Set stablePlane) (hP : planeCell short ∪ planeCell long ⊆ P0) :
    Finite (ZerothHomotopy ↥((planeCell short ∩ planeCell long) ∩ interior P0)) := by
  rcases m with k | k
  · have hz : (word long).length - (word short).length = 0 := hgap.symm
    have heq : (word short).length = (word long).length := by omega
    exact all_threshold_equal_scale_open_pair_path_components_finite
      q short long hs hl heq P0 hP
  · exact all_mixed_open_components_finite k short long hlen hgap hoff P0 hP

/-- Every actual complete stopping pair, at every threshold and in every
ambient set containing both whole cells, has finitely many REAL open path
components and connected components. All 19+28 classes and empty contacts
are discharged internally, with all original tails and address aliases. -/
theorem all_threshold_actual_open_pair_components_finite
    (q : ℕ) (b c : OriginalStopping.Blocks) (hb : StopsAt q b) (hc : StopsAt q c)
    (P0 : Set stablePlane) (hP : planeCell b ∪ planeCell c ⊆ P0) :
    Finite (ZerothHomotopy ↥((planeCell b ∩ planeCell c) ∩ interior P0)) ∧
    Finite (ConnectedComponents ↥((planeCell b ∩ planeCell c) ∩ interior P0)) := by
  have hfinite :
      Finite (ZerothHomotopy ↥((planeCell b ∩ planeCell c) ∩ interior P0)) := by
    rcases all_threshold_stopping_pair_whole_classified q b c hb hc with
      hempty | ⟨short, long, m, horient, hlen, hgap, hoff, _⟩
    · rw [hempty, empty_inter]
      exact finite_components_of_finite _ Set.finite_empty
    · rcases horient with ⟨hs, hl⟩ | ⟨hs, hl⟩
      · subst short
        subst long
        exact classified_actual_open_components_finite q b c hb hc
          m hlen hgap hoff P0 hP
      · subst short
        subst long
        have hPc : planeCell c ∪ planeCell b ⊆ P0 := by
          rw [union_comm]
          exact hP
        have hf := classified_actual_open_components_finite q c b hc hb
          m hlen hgap hoff P0 hPc
        rwa [inter_comm (planeCell c) (planeCell b)] at hf
  letI := hfinite
  exact ⟨hfinite, finite_connectedComponents_of_zeroth _⟩

/-- The member predicate is completely arbitrary. Finiteness of its actual
domain comes from complete stopping words; no frozen macro, owner list,
component label, geometry certificate, or caller finiteness is assumed. -/
theorem full_predicate_open_attachment_components_finite
    (q : ℕ) (P : OriginalStopping.Blocks → Prop) (newCell : OriginalStopping.Blocks) (hn : StopsAt q newCell)
    (P0 : Set stablePlane)
    (hP0 : (⋃ b : {b : OriginalStopping.Blocks // StopsAt q b ∧ P b}, planeCell b.val) ∪
      planeCell newCell ⊆ P0) :
    Finite (ZerothHomotopy ↥(((⋃ b : {b : OriginalStopping.Blocks // StopsAt q b ∧ P b},
      planeCell b.val) ∩ planeCell newCell) ∩ interior P0)) ∧
    Finite (ConnectedComponents ↥(((⋃ b : {b : OriginalStopping.Blocks // StopsAt q b ∧ P b},
      planeCell b.val) ∩ planeCell newCell) ∩ interior P0)) := by
  classical
  have hf : {b : OriginalStopping.Blocks | StopsAt q b ∧ P b}.Finite :=
    (stoppingWords_finite q).subset (fun _ hb => hb.1)
  letI : Finite {b : OriginalStopping.Blocks // StopsAt q b ∧ P b} := hf.to_subtype
  let C : {b : OriginalStopping.Blocks // StopsAt q b ∧ P b} → Set stablePlane :=
    fun b => (planeCell b.val ∩ planeCell newCell) ∩ interior P0
  have hgeometry (b : {b : OriginalStopping.Blocks // StopsAt q b ∧ P b}) :
      Finite (ZerothHomotopy ↥(C b)) := by
    have hp : planeCell b.val ∪ planeCell newCell ⊆ P0 := by
      intro x hx
      rcases hx with hx | hx
      · exact hP0 (Or.inl (mem_iUnion.mpr ⟨b, hx⟩))
      · exact hP0 (Or.inr hx)
    exact (all_threshold_actual_open_pair_components_finite
      q b.val newCell b.property.1 hn P0 hp).1
  have hcover : ((⋃ b : {b : OriginalStopping.Blocks // StopsAt q b ∧ P b}, planeCell b.val) ∩
      planeCell newCell) ∩ interior P0 = ⋃ b, C b := by
    rw [iUnion_inter, iUnion_inter]
  have hfinite := finite_union_components C _ hgeometry hcover
  letI := hfinite
  exact ⟨hfinite, finite_connectedComponents_of_zeroth _⟩

end RauzyN4.R148AllActualOpenPortComponents
