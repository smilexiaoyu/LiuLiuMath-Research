import RauzyN4.BingCrossBoundaryRetiming
import RauzyN4.BingFiniteFlagMarks

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingPrescribedCrossingMarks
open BingRadialSuccessor (E A)
open BingActualRimDiameterFloor (pole)
open BingCrossBoundaryFirstStep (First)
open BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false

/-- A prescribed injective family of source parameters on the original unit sphere. -/
structure Sources (ι : Type*) where
  point : ι → E
  in_sphere : ∀ i, point i ∈ A
  injective : Function.Injective point

def SourceChoice {ι : Type*} (labels : Option (Sources ι)) (src : ι → E) : Prop :=
  match labels with
  | none => Nonempty ι → ∃ i, src i = pole
  | some label => src = label.point

/-- Re-mark the target frontier of the existing first transition inside the actual
tile interior while preserving its whole solid and its two global estimates. -/
theorem align_first {ι : Type*} [Finite ι] (labels : Option (Sources ι))
    {D₀ D W : Set E} {H g : E ≃ₜ E} {first tail : ℝ} (step : First D₀ D W H g first tail)
    (root : H '' A = frontier D₀) (hD : IsPLBall 3 D) (inside : D ⊆ euclideanInside)
    (work : IsPLBall 3 W) (enclose : euclideanTile ⊆ interior W)
    (cost : diam W < first) (invCost : diam (H.symm '' W) < first)
    {z : E} (anchor : (H.trans g) pole = z)
    (x : ι → E) (inj : Function.Injective x) (old : ∀ i, x i ∈ frontier D) :
    ∃ j : E ≃ₜ E, First D₀ D W H j first tail ∧
      match labels with
      | none => (H.trans j) pole = z
      | some label => ∀ i, (H.trans j) (label.point i) = x i := by
  cases labels with
  | none => exact ⟨g,step,anchor⟩
  | some label =>
    let L := H.trans g
    have sphere : L '' A = frontier D := step.chart root
    obtain ⟨f,pl,fixIn,stable,pts⟩ := BingFiniteFlagMarks.finite_frontier_marks
      hD euclideanInside_isOpen (hD.isPolyhedron.isClosed.frontier_subset.trans inside)
      (L ∘ label.point) x (L.injective.comp label.injective) inj
      (fun i => sphere.subset (mem_image_of_mem L (label.in_sphere i))) old
    exact ⟨g.trans f,BingCrossBoundaryRetiming.retimed_first_of_solid step work cost invCost
      pl stable fixIn enclose,pts⟩

end RauzyN4.BingPrescribedCrossingMarks
