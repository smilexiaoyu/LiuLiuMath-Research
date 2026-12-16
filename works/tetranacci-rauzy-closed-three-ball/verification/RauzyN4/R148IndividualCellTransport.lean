import RauzyN4.R148GlobalRowTransport

noncomputable section
open Set DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.R148IndividualCellTransport
open BingActualCubicalCells BingActualMacroShelling BingLiteralPLFrameRealization
open R148GlobalLabelContext R148ActualLabelBinding R148TypedLabelCells R148GlobalRowTransport
open R148CompleteLabelData R148CompleteMacroContexts
set_option autoImplicit false

private theorem translate_cell {d : ℕ} {S B : Set E3} (h : IsPLCellOn d S B) (v : E3) :
    IsPLCellOn d ((euclideanTranslation v) '' S) ((euclideanTranslation v) '' B) := by
  obtain ⟨q,hq,hB⟩ := chart_of_euclidean_cell h
  have poly : IsPolyhedron S := (show IsPLBall d S from ⟨q,hq⟩).isPolyhedron
  have aff := isPiecewiseAffineOn_of_affine (euclideanTranslation v) isOpen_univ
  have inj : Function.Injective (euclideanTranslation v) := by
    intro x y e
    change v+x = v+y at e
    exact add_left_cancel e
  have ht := isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn poly
    (aff.mono_of_isPolyhedron poly (subset_univ _)) inj.injOn.bijOn_image
  have hcell := isPLCellOn_id_of_isPLBall (hq.trans ht)
  simpa only [image_comp, image_id', hB] using hcell

/-- Only the normalized, individually specified model charts are consumed.
The absolute roots and both sides of their complete lower traces are
obtained internally from the full-label registration. -/
theorem individuals_of_models (b : Bool)
    (h : ∀ (c : Context) (r : Entry) (k : Kind), r ∈ entries c → (r,k) ∈ placed c →
      IsPLCellOn (dim k) (physicalProjection '' model b c r k)
        (physicalProjection '' (model b c r k ∩ rim b c k))) : IndividualCells (level b) := by
  intro d hd i
  obtain ⟨c,z,r,k,_,hr,hp,eqd,_,both⟩ := global_row d i
  have eqn (S : Set R4) : place b z '' S =
      (euclideanTranslation (physicalProjection (latticeVec (R148EqualDepthMacroTranslation.linearIter z (level b)))))
        '' (physicalProjection '' S) := by
    rw [image_image]
    apply congrArg (fun f : R4 → E3 => f '' S)
    funext a
    change place b z a =
      physicalProjection (latticeVec (R148EqualDepthMacroTranslation.linearIter z (level b))) +
        physicalProjection a
    rw [place_eq,add_comm]
  have H := translate_cell (h c r k hr hp)
    (physicalProjection (latticeVec (R148EqualDepthMacroTranslation.linearIter z (level b))))
  rw [← eqn,← eqn,eqd] at H
  have main := (both b).1
  have boundary := (both b).2
  rw [inter_comm] at boundary
  rw [boundary,main]
  exact H

end RauzyN4.R148IndividualCellTransport
