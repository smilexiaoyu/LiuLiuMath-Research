import RauzyN4.R148ActualStoppingCellANE
import RauzyN4.R148ActualSecondMacroSupportOpenPort
import RauzyN4.R148ActualSecondMacroWholePredecessorContacts
import RauzyN4.R148ActualCofinalStoppingCores
import RauzyN4.R148ClosedSideFrontierDeformation
import RauzyN4.RootLocalTopology
import RauzyN4.RootLocalPaths
import RauzyN4.OriginalRootANRFinal
import Mathlib.Tactic

/-!
Staging-only ambient data for the actual second selected pair.  This source is
not installed in native n4 and was not compiled in the author turn.

The two carriers are literal Euclidean images of the two actual complete
stopping cells.  Their seam is the literal intersection, identified with the
actual root-2 contact by the existing whole-contact homeomorphism.  The only
retractions exported here are those obtained from the actual MetricANR
certificates; no finite-PC-to-ANR or pair-to-NDR theorem is assumed.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148EUActualSecondPairAmbientRetracts

open RauzyN4.R148ActualClosedSideANE
open RauzyN4.R148ActualEuclideanBoundarySphere
open RauzyN4.R148ActualSphereCompactification
open RauzyN4.R148ActualSecondMacroLiteralCells
open RauzyN4.R148ActualSecondMacroSupportOpenPort
open RauzyN4.R148ActualSecondMacroWholePredecessorContacts
open RauzyN4.OriginalStopping

abbrev Space3 := R148ActualEuclideanBoundarySphere.Space3

universe u

def pairEuclideanCell (i : Fin 2) : Set Space3 :=
  planeEuclideanHomeomorph '' planeCell (secondNewCell i)

def pairEuclideanSeam : Set Space3 :=
  pairEuclideanCell 0 ∩ pairEuclideanCell 1

def pairEuclideanCellHomeomorph (i : Fin 2) :
    ↥(planeCell (secondNewCell i)) ≃ₜ ↥(pairEuclideanCell i) :=
  planeEuclideanHomeomorph.image (planeCell (secondNewCell i))

theorem secondNewContact_eq_secondNewCell_inter :
    secondNewContact =
      planeCell (secondNewCell 0) ∩ planeCell (secondNewCell 1) := by
  simp [secondNewContact, secondNewCell, secondNewIndex,
    secondMacroNew0, secondMacroNew1]

theorem pairEuclideanSeam_eq_image :
    pairEuclideanSeam = planeEuclideanHomeomorph '' secondNewContact := by
  unfold pairEuclideanSeam pairEuclideanCell
  rw [secondNewContact_eq_secondNewCell_inter]
  ext z
  constructor
  · rintro ⟨⟨x, hx, hxz⟩, ⟨y, hy, hyz⟩⟩
    have hxy : x = y := planeEuclideanHomeomorph.injective (hxz.trans hyz.symm)
    exact ⟨x, ⟨hx, hxy.symm ▸ hy⟩, hxz⟩
  · rintro ⟨x, ⟨hx, hy⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, ⟨x, hy, rfl⟩⟩

def pairEuclideanSeamHomeomorph :
    ↥(rootContact 2) ≃ₜ ↥pairEuclideanSeam :=
  (secondNewContactRootHomeomorph.trans
      (planeEuclideanHomeomorph.image secondNewContact)).trans
    (Homeomorph.setCongr pairEuclideanSeam_eq_image.symm)

theorem pairEuclideanCell_isCompact (i : Fin 2) :
    IsCompact (pairEuclideanCell i) := by
  exact (RauzyN4.R148ActualCofinalStoppingCores.whole_planeCell_isCompact
    (secondNewCell i)).image planeEuclideanHomeomorph.continuous

theorem pairEuclideanCell_isClosed (i : Fin 2) :
    IsClosed (pairEuclideanCell i) :=
  (pairEuclideanCell_isCompact i).isClosed

theorem pairEuclideanCell_nonempty (i : Fin 2) :
    (pairEuclideanCell i).Nonempty := by
  obtain ⟨x, hx⟩ :=
    (AffineCylinderInteriors.planeCylinder_interior_nonempty
      (word (secondNewCell i))).mono interior_subset
  have hx' : x ∈ planeCell (secondNewCell i) := by
    rw [planeCell_eq_planeCylinder]
    exact hx
  exact ⟨planeEuclideanHomeomorph x, ⟨x, hx', rfl⟩⟩

theorem pairEuclideanSeam_isCompact :
    IsCompact pairEuclideanSeam := by
  letI : CompactSpace (rootContact 2) :=
    isCompact_iff_compactSpace.mp (rootContact_isCompact 2)
  let f : C(↥(rootContact 2), Space3) :=
    { toFun := fun x =>
        ((pairEuclideanSeamHomeomorph x : pairEuclideanSeam) : Space3)
      continuous_toFun :=
        continuous_subtype_val.comp pairEuclideanSeamHomeomorph.continuous }
  have hrange : Set.range f = pairEuclideanSeam := by
    apply Set.Subset.antisymm
    · rintro y ⟨x, rfl⟩
      exact (pairEuclideanSeamHomeomorph x).property
    · intro y hy
      let z : pairEuclideanSeam := ⟨y, hy⟩
      refine ⟨pairEuclideanSeamHomeomorph.symm z, ?_⟩
      exact congrArg Subtype.val
        (pairEuclideanSeamHomeomorph.apply_symm_apply z)
  rw [← hrange]
  exact isCompact_range f.continuous

theorem pairEuclideanSeam_isClosed :
    IsClosed pairEuclideanSeam :=
  pairEuclideanSeam_isCompact.isClosed

theorem pairEuclideanSeam_nonempty :
    pairEuclideanSeam.Nonempty := by
  obtain ⟨x, hx⟩ := (rootContact_isPathConnected 2).nonempty
  let z : rootContact 2 := ⟨x, hx⟩
  exact ⟨(pairEuclideanSeamHomeomorph z : Space3),
    (pairEuclideanSeamHomeomorph z).property⟩

/-! Actual metric ANR transport.  The cell result is the exported whole-cell
ANR from `R148ETActualCellANR`; the seam result is transported from the
literal root-2 ANR through the actual contact homeomorphism. -/
theorem pairEuclideanCell_metricANR (i : Fin 2) :
    ANR.MetricANR.{0,u} (↥(pairEuclideanCell i)) := by
  exact ANR.metricANR_of_homeomorph (pairEuclideanCellHomeomorph i).symm
    (RauzyN4.R148ETActualCellANR.originalStopping_planeCell_metricANR
      (secondNewCell i))

theorem pairEuclideanSeam_metricANR :
    ANR.MetricANR.{0,u} (↥pairEuclideanSeam) := by
  exact ANR.metricANR_of_homeomorph pairEuclideanSeamHomeomorph.symm
    (RauzyN4.OriginalExtensor.original_roots_ANR 2)

/-! Retraction data in the literal ambient `Space3`. -/
theorem pairEuclideanCell_neighborhoodRetraction (i : Fin 2) :
    ANR.NeighborhoodRetraction
      (subspaceInclusion (pairEuclideanCell i)) := by
  exact pairEuclideanCell_metricANR i Space3 inferInstance
    (subspaceInclusion (pairEuclideanCell i))
    (IsClosedEmbedding.subtypeVal (pairEuclideanCell_isClosed i))

theorem pairEuclideanSeam_neighborhoodRetraction :
    ANR.NeighborhoodRetraction (subspaceInclusion pairEuclideanSeam) := by
  exact pairEuclideanSeam_metricANR Space3 inferInstance
    (subspaceInclusion pairEuclideanSeam)
    (IsClosedEmbedding.subtypeVal pairEuclideanSeam_isClosed)

/-! CH's literal segment tube, specialized to the seam projection and the
cell-0 retraction neighborhood.  This is the exact data consumed by the NDR
staging source; it does not assert a pair NDR conclusion. -/
structure ActualSecondPairSegmentData where
  VS : Set Space3
  NC0 : Set Space3
  U : Set Space3
  hVS : IsOpen VS
  hNC0 : IsOpen NC0
  hU : IsOpen U
  hSV : pairEuclideanSeam ⊆ VS
  hC0N : pairEuclideanCell 0 ⊆ NC0
  hSNC0 : pairEuclideanSeam ⊆ NC0
  hSU : pairEuclideanSeam ⊆ U
  rS : C(VS, pairEuclideanSeam)
  rC0 : C(NC0, pairEuclideanCell 0)
  rS_fixed : ∀ s : pairEuclideanSeam,
    rS ⟨s.val, hSV s.property⟩ = s
  rC0_fixed : ∀ c : pairEuclideanCell 0,
    rC0 ⟨c.val, hC0N c.property⟩ = c
  hUV : U ⊆ VS
  segment_in_NC0 : ∀ (t : unitInterval) (x : U),
    (1 - (t : ℝ)) • (x : Space3) +
        (t : ℝ) • (rS ⟨x.val, hUV x.property⟩ : Space3) ∈ NC0

theorem pairEuclideanSeam_segment_neighborhood :
    Nonempty ActualSecondPairSegmentData := by
  obtain ⟨VS, hVS, hSV₀, rS, hrS⟩ :=
    pairEuclideanSeam_neighborhoodRetraction
  have hSV : pairEuclideanSeam ⊆ VS := fun s hs => hSV₀ ⟨s, hs⟩
  obtain ⟨NC0, hNC0, hC0N₀, rC0, hrC0⟩ :=
    pairEuclideanCell_neighborhoodRetraction 0
  have hC0N : pairEuclideanCell 0 ⊆ NC0 := fun c hc => hC0N₀ ⟨c, hc⟩
  have hSC0 : pairEuclideanSeam ⊆ pairEuclideanCell 0 := inter_subset_left
  have hSNC0 : pairEuclideanSeam ⊆ NC0 := hSC0.trans hC0N
  obtain ⟨U, hU, hSU, hUV, hsegments⟩ :=
    R148ClosedSideFrontierDeformation.exists_open_segment_neighborhood
      pairEuclideanSeam VS hVS hSV rS hrS NC0 hNC0 hSNC0
  exact ⟨{
    VS := VS
    NC0 := NC0
    U := U
    hVS := hVS
    hNC0 := hNC0
    hU := hU
    hSV := hSV
    hC0N := hC0N
    hSNC0 := hSNC0
    hSU := hSU
    rS := rS
    rC0 := rC0
    rS_fixed := hrS
    rC0_fixed := hrC0
    hUV := hUV
    segment_in_NC0 := hsegments }⟩

end RauzyN4.R148EUActualSecondPairAmbientRetracts
