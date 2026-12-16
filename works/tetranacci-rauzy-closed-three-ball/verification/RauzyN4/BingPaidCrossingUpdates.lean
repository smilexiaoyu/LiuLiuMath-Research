import RauzyN4.BingPaidCrossingCells
import RauzyN4.BingTwoLocalUpdates

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingPaidCrossingUpdates

open BingRadialSuccessor (E)
open BingTransversePrismPair (Space mark)
open BingPaidCrossingCells (Paid physical)
open BingShortAffineSlices (Height)
open BingPhysicalTransversePair (boxCell)
open BingTwoLocalUpdates (Carries Updates)
set_option autoImplicit false
set_option Elab.async false

/-- The two supported maps act on the actual old and new surface intersections.
Both complete disks, their common trace, and the intermediate coordinate change
use one positive physical width. -/
theorem paid_two_moves {S T U : Set E} {H : E ≃ₜ E} {x y : E} {ε w : ℝ}
    {Q : Space ≃ᵃ[ℝ] E} {a b : Height} (P : Paid S T H x y ε Q a b U w) :
    ∃ d > (0 : ℝ), d ≤ w ∧ ∀ r ∈ Ioo (0 : ℝ) d, ∃ h k : E ≃ₜ E,
      let G := physical Q a b
      let C := fun i => boxCell G i r
      Updates G H h k U r ε ∧ (h.trans k) x = y ∧
      (∀ i, Carries (h.trans k) (C i) (C i) ∧ Carries (h.trans k) (S ∩ C i) (T ∩ C i)) ∧
      Carries (h.trans k) (S ∩ (C false ∩ C true)) (T ∩ (C false ∩ C true)) := by
  let G := physical Q a b
  have axisU := P.axis.subset.trans P.segment_in
  obtain ⟨w',pos,all⟩ := BingTwoLocalUpdates.exists_two_updates G H
    (BingPaidCrossingCells.physical_pl Q a b) P.open_window axisU
    P.bounded P.inverse_bounded P.forward_cost P.inverse_cost
  refine ⟨min w w',lt_min P.positive pos,min_le_left _ _,?_⟩
  intro r hr
  have paidWidth : r ∈ Ioo (0:ℝ) w := ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩
  obtain ⟨h,k,steps⟩ := all r ⟨hr.1,hr.2.trans_le (min_le_right _ _)⟩
  let f := h.trans k
  let C := fun i => boxCell G i r
  have back {L M : Set E} (eq : f '' L = M) : f.symm '' M = L := by
    rw [← eq,f.image_symm,f.preimage_image]
  have sets (i : Bool) : Carries f (C i) (C i) ∧ Carries f (S ∩ C i) (T ∩ C i) := by
    have box : f '' C i = C i := by
      change (k ∘ h) '' C i = C i
      rw [image_comp,show h '' C i = C i from steps.first.preserve_cells i,
        show k '' C i = C i from steps.second.preserve_cells i]
    obtain ⟨oldDisk,newDisk⟩ := (P.uniform_width r paidWidth).2.2.1 i
    refine ⟨⟨box,back box⟩,?_⟩
    change Carries f (S ∩ boxCell (physical Q a b) i r) (T ∩ boxCell (physical Q a b) i r)
    rw [oldDisk,newDisk]
    exact (steps.complete_disks i).1
  have meet : f '' (S ∩ (C false ∩ C true)) = T ∩ (C false ∩ C true) := by
    rw [← inter_assoc,image_inter f.injective,(sets false).2.forward,(sets true).1.forward,inter_assoc]
  refine ⟨h,k,steps,?_,sets,⟨meet,back meet⟩⟩
  exact (congrArg f P.old_mark.symm).trans (steps.composite_mark.trans P.new_mark)

end RauzyN4.BingPaidCrossingUpdates
