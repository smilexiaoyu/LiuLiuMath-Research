import RauzyN4.OriginalLoopFrames
import RauzyN4.BoundedLoopPathAlgebra

/-! The loop on one exact original segment versus its selected finite graph
bridge is itself an arbitrary loop in ONE normalized smaller coface. It
becomes a strict-H recursive input with all original parameters preserved. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.Coloured.Common.OriginalLC1
open Cofaces Cofaces.Shared KeyWords AllLoopFill
set_option maxHeartbeats 5000000

namespace Expanded
variable {i : CoId} (E : Expanded i) {a : E.Y} {p : Path a a} (D : E.Subdivision p)

def differenceLoop (k : ℕ) : Path (E.sample D k) (E.sample D k) :=
  (D.piece k).trans (E.replacement D k).symm

theorem difference_coface (k : ℕ) (t : unitInterval) :
    (E.differenceLoop D k t).val ∈ carrier (E.cells (D.label k)) := by
  unfold differenceLoop
  rw [Path.trans_apply]
  split_ifs
  · exact E.openLabel_in_carrier _ (D.piece_mem k _)
  · exact E.replacement_coface D k _

def differenceIndex (k : ℕ) : LoopIndex :=
  normalizedLoop (E.normRow (D.label k)) (E.normShift (D.label k))
    ((E.differenceLoop D k).map continuous_subtype_val)
    (fun t => by rw [← E.normCarrier (D.label k)]; exact E.difference_coface D k t)

theorem affine_normalized (b : Z4) (x : R4) :
    branchAffine (integerM b) (x-proj b)=H x := by
  unfold branchAffine
  rw [proj_integerM]
  have he : H (x-proj b)=H x-H (proj b) := by simp [H,M_sub,P_sub]
  rw [he]
  abel

variable (s : LoopIndex) (hi : i=s.row)

def differenceTemplate (k : ℕ) :
    AllLoopFill.Template boundary carriers s
      ((E.differenceLoop D k).map E.toOriginal.continuous)
      (Path.refl (E.toOriginal (E.sample D k))) := by
  let t := E.differenceIndex D k
  let l := integerM (E.normShift (D.label k))
  have hc : carriers.child s t l := by
    change branchAffine l '' K (E.normRow (D.label k)) ⊆ K s.row
    rw [← hi]
    exact E.normChild_subset (D.label k)
  let T := AllLoopFill.Template.child (D:=boundary) (C:=carriers) s t l hc
  have he : E.toOriginal (E.sample D k)=branchAffine l (boundary.base t) := by
    change H (E.sample D k).val=branchAffine l ((E.sample D k).val-proj (E.normShift (D.label k)))
    exact (affine_normalized _ _).symm
  refine (T.pathCast he he).cast ?_ ?_
  · apply Path.ext
    funext u
    change branchAffine l (((E.differenceLoop D k) u).val-proj (E.normShift (D.label k)))=
      H ((E.differenceLoop D k) u).val
    exact affine_normalized _ _
  · apply Path.ext
    funext u
    exact he.symm

def segmentTemplate (k : ℕ) :
    AllLoopFill.Template boundary carriers s ((D.piece k).map E.toOriginal.continuous)
      ((E.replacement D k).map E.toOriginal.continuous) :=
  AllLoopFill.replaceFromDifference boundary carriers s E.toOriginal
    (fun x => by change E.toOriginal x ∈ K s.row; rw [← hi]; exact E.toOriginal_mem x)
    (D.piece k) (E.replacement D k) (E.differenceTemplate D s hi k)

end Expanded
end RauzyN4.Coloured.Common.OriginalLC1
