import RauzyN4.R148ActualClosedSideANE
import RauzyN4.R148ActualClosedSidesSimplyConnected
import RauzyN4.R148ActualSecondMacroWholePredecessorContacts

/-!
Staging-only candidate.  This file is intentionally not installed in the
native n4 source tree and has not been compiled here.

The input is the literal whole-side metric ANE/ANR certificate for
`euclideanTile`, transported through the existing actual stopping-cell
homeomorphism.  It asserts no ANR/NDR property for an open cut, seam,
attachment, or finite union, and uses no finite-PC-to-ANR inference.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148ETActualCellANR

open RauzyN4.R148ActualClosedSideANE
open RauzyN4.R148ActualClosedSidesSimplyConnected
open RauzyN4.R148ActualEuclideanBoundarySphere
open RauzyN4.R148ActualSecondMacroWholePredecessorContacts
open RauzyN4.OriginalStopping

universe u v

/-! There is no native `MetricANE` homeomorph transport in
`MetricANRCriterion.lean`; this is the direct universal-extension transport.
The native `ANR.metricANR_of_homeomorph` is used below for the ANR theorem. -/
theorem metricANE_of_homeomorph
    {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z]
    (e : X ≃ₜ Z) (h : ANR.MetricANE.{u,v} Z) :
    ANR.MetricANE.{u,v} X := by
  intro Y _ A hA f
  let fZ : C(A, Z) := (e : C(X, Z)).comp f
  obtain ⟨U, hU, hAU, F, hF⟩ := h Y inferInstance A hA fZ
  refine ⟨U, hU, hAU, (e.symm : C(Z, X)).comp F, ?_⟩
  intro a
  change e.symm (F ⟨a.val, hAU a.property⟩) = f a
  calc
    e.symm (F ⟨a.val, hAU a.property⟩) = e.symm (fZ a) :=
      congrArg e.symm (hF a)
    _ = f a := by simp [fZ]

/-! The literal source-side homeomorphism is

  `planeCell blocks ≃ₜ planeTranslate 0 ≃ₜ euclideanTile`.

The first factor is the existing full stopping-cell identity; the second is
the actual Euclidean coordinate homeomorphism. -/
def originalStoppingCellToEuclideanTile (blocks : OriginalStopping.Blocks) :
    ↥(OriginalStopping.planeCell blocks) ≃ₜ ↥euclideanTile :=
  (originalTileStoppingCellHomeomorph blocks).symm.trans
    originalTileEuclideanHomeomorph

theorem originalStopping_planeCell_metricANE (blocks : OriginalStopping.Blocks) :
    ANR.MetricANE.{0,u} (↥(OriginalStopping.planeCell blocks)) :=
  metricANE_of_homeomorph (originalStoppingCellToEuclideanTile blocks)
    euclideanTile_metricANE

theorem originalStopping_planeCell_metricANR (blocks : OriginalStopping.Blocks) :
    ANR.MetricANR.{0,u} (↥(OriginalStopping.planeCell blocks)) :=
  ANR.metricANR_of_homeomorph (originalStoppingCellToEuclideanTile blocks)
    euclideanTile_metricANR

theorem secondNewCell_metricANE (i : Fin 2) :
    ANR.MetricANE.{0,u}
      (↥(OriginalStopping.planeCell (secondNewCell i))) :=
  originalStopping_planeCell_metricANE (secondNewCell i)

theorem secondNewCell_metricANR (i : Fin 2) :
    ANR.MetricANR.{0,u}
      (↥(OriginalStopping.planeCell (secondNewCell i))) :=
  originalStopping_planeCell_metricANR (secondNewCell i)

end RauzyN4.R148ETActualCellANR
