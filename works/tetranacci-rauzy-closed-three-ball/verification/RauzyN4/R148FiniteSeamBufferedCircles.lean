import RauzyN4.R148FixedProtectedBuffers
import RauzyN4.R148FiniteSeamLoopApproximation

/-!
A finite-seam buffered circle for every actual current refinement.

The protected buffer and its whole filling contraction are chosen before
the refinement.  The actual loop approximation is homotopic to the seed
as a quotient-circle map in the SAME protected open set.  Its entire
compact carrier is then used as the domain of a genuine closed loop.
Homotopy invariance of actual integral H1, evaluated on circleClass, gives
the nonzero class in the punctured filling region.  The whole carrier's
filling inclusion is nullhomotopic, so embedded-circle extraction captures
the entire fixed inner closed Cell and retains finite seam intersection.

No finite approximation, winding preservation, carrier contraction, chart,
mesh, or circle partition is supplied by the caller.
-/

noncomputable section

open Set Topology
open DifferentialGeometry.Topology

namespace RauzyN4.R148FiniteSeamBufferedCircles

open R148FiniteJordanProtection R148JordanRefinementTree
open R148ProtectedFreeLoops R148FiniteSeamLoopApproximation
open R148FixedProtectedBuffers R148FiniteCrosscutInsertion

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000

/-- The literal closed loop in its entire actual ambient carrier.  This is
a continuous map into the carrier subtype, not an abstract image cycle. -/
def carrierLoop {H : Set BoundarySpace} (f : ClosedLoop H) :
    ClosedLoop (loopCarrier f) :=
  ⟨{
    toFun t := ⟨(ambientLoop f).val t,mem_range_self t⟩
    continuous_toFun := (ambientLoop f).val.continuous.subtype_mk _ },by
      apply Subtype.ext
      exact (ambientLoop f).property⟩

/-- The carrier lift returns the original closed loop after the actual
subtype inclusion.  All coordinates agree before quotienting the interval. -/
theorem map_carrierLoop {H : Set BoundarySpace} (f : ClosedLoop H)
    (hKH : loopCarrier f ⊆ H) :
    map (carrierInclusion hKH) (carrierLoop f) = f := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  apply Subtype.ext
  rfl

/-- This buffer was fixed before T.  Both nonzero winding and nullhomotopy
of the WHOLE future carrier are derived here from its genuine seed and
filling contraction, rather than added as geometric input assumptions. -/
theorem exists_finite_seam_buffered_circle {P : Cell} (T : Refinement P)
    {p : BoundarySpace} {O : Set BoundarySpace}
    (B : FixedProtectedBuffer p O) :
    ∃ J : Cell, p ∈ J.inside ∧ J.closed ⊆ B.region ∧
      B.inner.closed ⊆ J.inside ∧ (range J.circle ∩ T.seams).Finite := by
  obtain ⟨approximate,hhom,hK,hKH,hfinite⟩ :=
    exists_finite_seam_loop_approximation T B.protectedOpen
      B.protectedOpen_isOpen B.seed
  let K : Set BoundarySpace := loopCarrier approximate
  let initial : ClosedLoop K := carrierLoop approximate
  have hKU : K ⊆ B.region \ {p} := hKH.trans B.protected_deleted
  have hmap : map (carrierInclusion hKU) initial =
      map (carrierInclusion B.protected_deleted) approximate := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    apply Subtype.ext
    rfl
  -- This is the actual H1 equality of the SAME-H circle maps.  In
  -- particular, no homotopy of unclosed interval paths is used.
  have hclass : loopClass B.seed = loopClass approximate :=
    congrArg (fun v => v circleClass)
      (integralSingularHomologyMap_homotopic 1 hhom)
  have hmappedClass :
      loopClass (map (carrierInclusion B.protected_deleted) B.seed) =
      loopClass (map (carrierInclusion B.protected_deleted) approximate) := by
    -- loopClass_map proves this via toCircle_map and actual H1 composition.
    rw [loopClass_map,loopClass_map,hclass]
  have hn : realizedClass hKU initial ≠ 0 := by
    rw [realizedClass,hmap,← hmappedClass]
    exact B.seed_nonzero
  have hnull : (carrierInclusion (hKU.trans sdiff_subset) :
      C(K,B.region)).Nullhomotopic :=
    B.whole_carrier_filling_nullhomotopic hKH
  have hKD : Disjoint K B.inner.closed := by
    apply disjoint_left.mpr
    intro x hx hD
    exact (hKH hx).2 hD
  obtain ⟨J,hpJ,hJU,hDJ,_hJK,hJfinite⟩ :=
    protected_circle_capturing_closed_cell T K B.region hK B.region_open
      B.region_proper p B.center_region hKU initial hn hnull
      B.inner B.center_inner hKD hfinite
  exact ⟨J,hpJ,hJU,hDJ,hJfinite⟩

end RauzyN4.R148FiniteSeamBufferedCircles
