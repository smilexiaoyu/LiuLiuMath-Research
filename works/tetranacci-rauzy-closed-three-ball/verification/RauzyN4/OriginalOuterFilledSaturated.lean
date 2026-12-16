import RauzyN4.RelativeOuterMinimal
import RauzyN4.OriginalLayerRootGerm
import RauzyN4.OriginalCavityCore
import RauzyN4.OriginalClosedSideGeometry

/-! Cross-stage rooted exterior saturation with whole-core sphere filling,
retaining the exact fixed-point identity for the produced support stage.
The least-cost actual rooted enlargement is captured in a LATER original
compact interlayer and filled there. This preserves its minimum cost and
therefore its actual outer incompressibility. The same early root/end is
fixed throughout. No whole-core injectivity is asserted. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalOuterFilledSaturated
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalLayerPolyhedron OriginalRelativeLayerSource
open OriginalClosedSideGeometry OriginalSphereConfinementGoal OriginalLayerRootGerm
open MixedCoreGoal RelativeInnerCoreGoal RelativeOuterMinimal RelativeCavityPL
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
local instance : DecidableEq R3Coordinates := Classical.decEq _

private theorem inter_germ_trans {X : Type*} {A B C V W : Set X}
    (hAB : A ∩ V = B ∩ V) (hBC : B ∩ W = C ∩ W) :
    A ∩ (V ∩ W) = C ∩ (V ∩ W) := by
  ext x
  constructor
  · rintro ⟨hx, hv, hw⟩
    exact ⟨(hBC.subset ⟨(hAB.subset ⟨hx, hv⟩).1, hw⟩).1, hv, hw⟩
  · rintro ⟨hx, hv, hw⟩
    exact ⟨(hAB.symm.subset ⟨(hBC.symm.subset ⟨hx, hw⟩).1, hv⟩).1, hv, hw⟩

/-- A concrete original-end construction. `hfill` is the paid filling
property of the fixed early original tail, not a compactification or a
caller-supplied saturation operation. The later capture index is produced. -/
theorem exists_outer_filled_saturated
    (O : Set SphereThree) (hO : ControlledDomain O)
    (p : SphereThree) (hp : p ∉ O) (m n : ℕ) (hmn : m < n) (i : Index O)
    (hfill : TailSphereFilling O hO p (sequence O hO p hp m))
    (seed : MultiCoreIn (endCoordinates (sequence O hO p hp m) i))
    (hconn : IsConnected seed.carrier)
    (hprotected : Protected (rootCoordinates (sequence O hO p hp m) i) seed)
    (V₀ : Set R3Coordinates) (hV₀ : IsOpen V₀)
    (hSV₀ : rootCoordinates (sequence O hO p hp m) i ⊆ V₀)
    (hg₀ : seed.carrier ∩ V₀ = coordinateCarrier
      (sequence O hO p hp m) (sequence O hO p hp n) i ∩ V₀) :
    ∃ (k : ℕ) (A : MultiCoreIn (endCoordinates (sequence O hO p hp m) i)),
      n ≤ k ∧ m < k ∧
      RootedExpansion (rootCoordinates (sequence O hO p hp m) i) seed A ∧
      OuterIncompressible (by simp [R3Coordinates]) A ∧
      cost A ≤ cost seed ∧
      A.carrier ⊆ coordinateCarrier (sequence O hO p hp m) (sequence O hO p hp k) i ∧
      RetainedChartFillings.ChartSphereFilling p A.carrier ∧
      RelativeCavityHull.filled
        (coordinateCarrier (sequence O hO p hp m) (sequence O hO p hp k) i)
        A.carrier = A.carrier := by
  let C := sequence O hO p hp m
  let D := sequence O hO p hp n
  let S := rootCoordinates C i
  let U := endCoordinates C i
  have hside := original_closed_side C hp i
  obtain ⟨Q, hQ⟩ := exists_minimal seed hconn hprotected
  have hQimage : coordinateChart p '' Q.carrier ⊆
      OriginalIncompressibleEndSurfaces.closedEndBranch C i := by
    rintro x ⟨y, hy, rfl⟩
    exact Q.inside hy
  obtain ⟨k, hnk, hmk, hQW⟩ := coordinate_compact_capture_after
    O hO p hp m n i Q.carrier (isPolyhedron_space Q.complex).isCompact hQimage
  let F := sequence O hO p hp k
  let W := coordinateCarrier C F i
  obtain ⟨H⟩ := RelativeCavityPL.exists_filled W Q.complex (by simp [R3Coordinates])
    (coordinate_compact C F hp i) Q.manifold hQW
  have hHW : H.complex.space ⊆ W := by
    rw [H.space_eq]
    exact RelativeCavityHull.inside W Q.carrier hQW
  have hQH : Q.carrier ⊆ H.complex.space := by
    rw [H.space_eq]
    exact RelativeCavityHull.original_subset W Q.carrier
  let A : MultiCoreIn U := {
    complex := H.complex
    finite_faces := H.finite_faces
    manifold := H.manifold
    inside := fun x hx => OriginalCompactLayer.carrier_in_earlier_branch C F i (hHW hx)
  }
  obtain ⟨V, hV, hSV, hQg⟩ := hQ.1.germ
  obtain ⟨Z, hZ, hSZ, hWg⟩ := coordinate_germ C D F
    (OriginalLayerExhaustion.strict_nested O hO p hp hmn)
    (sequence_mono O hO p hp hnk) i
  let P := V ∩ (V₀ ∩ Z)
  have hP : IsOpen P := hV.inter (hV₀.inter hZ)
  have hSP : S ⊆ P := subset_inter hSV (subset_inter hSV₀ hSZ)
  have hQWg : Q.carrier ∩ P = W ∩ P :=
    inter_germ_trans hQg (inter_germ_trans hg₀ hWg)
  have hAg : A.carrier ∩ P = seed.carrier ∩ P := by
    ext x
    constructor
    · rintro ⟨hx, hv, hv₀, hz⟩
      have hqx : x ∈ Q.carrier :=
        (hQWg.symm.subset ⟨hHW hx, hv, hv₀, hz⟩).1
      exact ⟨(hQg.subset ⟨hqx, hv⟩).1, hv, hv₀, hz⟩
    · rintro ⟨hx, hp'⟩
      exact ⟨hQH (hQ.1.subset hx), hp'⟩
  have hA : RootedExpansion S seed A := {
    subset := hQ.1.subset.trans hQH
    connected := H.connected hQ.1.connected
    root_protected := RelativeClosedSideBarrier.protected_of_germ hside seed A
      (by simp [R3Coordinates]) hprotected P hP hSP hAg
    germ := ⟨P, hP, hSP, hAg⟩
  }
  have hcost : cost A ≤ cost Q := H.complexity_le
  have hmin : Minimal S seed A := hQ.replacement hA hcost
  have hWfill : RetainedChartFillings.ChartSphereFilling p W := by
    intro T hT hTin
    rw [coordinate_image C F hp i] at hTin
    obtain ⟨B, hBc, hBT, hB, hBin⟩ :=
      OriginalLayerSphereFilling.layer_filling_of_earlier_tail C F hp hfill i T hT hTin
    refine ⟨B, hBc, hBT, hB, ?_⟩
    rwa [coordinate_image C F hp i]
  have hAfill : RetainedChartFillings.ChartSphereFilling p A.carrier := by
    change RetainedChartFillings.ChartSphereFilling p H.complex.space
    rw [H.space_eq]
    exact RetainedChartFillings.chart_filling_of_retained p
      (RelativeCavityHull.retains_original_fillings W Q.carrier hQW) hWfill
  have hAsat : RelativeCavityHull.filled W A.carrier = A.carrier := by
    change RelativeCavityHull.filled W H.complex.space = H.complex.space
    rw [H.space_eq]
    exact RelativeCavityHull.idempotent W Q.carrier hQW
  exact ⟨k, A, hnk, hmk, hA, hmin.outer hside (by simp [R3Coordinates]),
    hmin.2 seed (RootedExpansion.refl seed hconn hprotected), hHW, hAfill, hAsat⟩

end RauzyN4.OriginalOuterFilledSaturated

