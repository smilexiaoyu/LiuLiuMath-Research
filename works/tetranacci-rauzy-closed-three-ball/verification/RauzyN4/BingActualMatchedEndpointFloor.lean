import RauzyN4.BingNestedTerminalFlags
import RauzyN4.BingJoinedAdjacentPatches
import RauzyN4.BingInheritedChartActual

/-! One fixed predecessor on the actual inside history has positive separation
from every later terminal, in physical coordinates and its inherited chart.
The same separation applies to the prescribed face matching. -/

noncomputable section

open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingActualMatchedEndpointFloor

open BingRadialSuccessor (E S2)
open BingTerminalHistory (Frame)
open BingInheritedChart (terminal)
open BingSharedFacePhysical (face PhysicalWitness)
open BingClosedCellSuccessor (BoundaryMatching)
open R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000

private theorem dist_floor_of_thickening {K U : Set E} {d : ℝ}
    (h : thickening d K ⊆ U) {x y : E} (hx : x ∈ K) (hy : y ∉ U) :
    d ≤ dist y x :=
  le_of_not_gt fun hlt => hy (h (mem_thickening_iff.mpr ⟨x,hx,hlt⟩))

/-- Once the actual predecessor index and inherited chart are fixed, the
same positive bound works on its whole surface against all later surfaces. -/
theorem actual_terminal_floor {a : E} (ha : a ∈ euclideanInside)
    {W : C(unitInterval × S2,E)} {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a W b n (F n) (F (n+1)))
    (k : ℕ) (H : E ≃ₜ E) :
    ∃ d > (0 : ℝ), ∀ m > k, ∀ x ∈ terminal s k, ∀ y ∈ terminal s m,
      d ≤ dist y x ∧ d ≤ dist (H.symm y) (H.symm x) := by
  let T := terminal s
  obtain ⟨D,hD,front,_,nested⟩ := BingNestedTerminalFlags.actual_inside_filled_terminals ha s
  change ∀ n, frontier (D n) = T n at front
  let U := interior (D (k+1))
  have ck : IsCompact (T k) :=
    (s k).selected.chosen.stage.isPLSphere.isPolyhedron.isCompact
  have openU : IsOpen U := isOpen_interior
  have oldU : T k ⊆ U := by
    rw [← front k]
    exact (hD k).isPolyhedron.isClosed.frontier_subset.trans (nested k (k+1) (Nat.lt_succ_self k))
  have laterU (m : ℕ) (hm : k < m) {y : E} (hy : y ∈ T m) : y ∉ U := by
    have sub : U ⊆ interior (D m) := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with eq | lt
      · subst m
        exact Subset.rfl
      · exact interior_subset.trans (nested (k+1) m lt)
    exact fun hyU => ((front m).symm.subset hy).2 (sub hyU)
  obtain ⟨d₀,hd₀,physical⟩ := ck.exists_thickening_subset_open openU oldU
  obtain ⟨d₁,hd₁,inverse⟩ := (ck.image H.symm.continuous).exists_thickening_subset_open
    (H.symm.isOpenMap U openU) (image_mono oldU)
  refine ⟨min d₀ d₁, lt_min hd₀ hd₁, ?_⟩
  intro m hm x hx y hy
  have absent := laterU m hm hy
  have absentInverse : H.symm y ∉ H.symm '' U := by
    rintro ⟨z,hz,he⟩
    exact absent (H.symm.injective he ▸ hz)
  exact ⟨(min_le_left _ _).trans (dist_floor_of_thickening physical hx absent),
    (min_le_right _ _).trans (dist_floor_of_thickening inverse
      (mem_image_of_mem H.symm hx) absentInverse)⟩

/-- The bound is chosen before the successor, common face, and matching.
On the old rim the target point is the image under the actual matching. -/
theorem matched_rim_floor {a : E} (ha : a ∈ euclideanInside)
    {W : C(unitInterval × S2,E)} {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a W b n (F n) (F (n+1)))
    (k : ℕ) (H : E ≃ₜ E) :
    ∃ d > (0 : ℝ), ∀ {l : ℕ}, k < l → ∀ {C : Bool → Set E} {S₀ Outer : Set E}
      {m₀ : BoundaryMatching C S₀ (terminal s k)}
      {m₁ : BoundaryMatching C (terminal s k) (terminal s l)},
      PhysicalWitness C m₀ m₁ Outer →
      ∀ x ∈ terminal s k ∩ face C,
        d ≤ dist (m₁.boundary false x) x ∧
        d ≤ dist (H.symm (m₁.boundary false x)) (H.symm x) := by
  obtain ⟨d,hd,lower⟩ := actual_terminal_floor ha s k H
  refine ⟨d,hd,?_⟩
  intro l hl C S₀ Outer m₀ m₁ physical x hx
  have hy := (physical.rim_image false).subset (mem_image_of_mem (m₁.boundary false) hx)
  exact lower l hl x hx.1 _ hy.1

/-- The input threshold must exceed the fixed predecessor's floor even
before mesh refinement. This compares the test on the prescribed vertex
image, including the mesh error, to the same floor. -/
theorem matched_rim_test_requires_floor {a : E} (ha : a ∈ euclideanInside)
    {W : C(unitInterval × S2,E)} {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a W b n (F n) (F (n+1)))
    (k : ℕ) (H : E ≃ₜ E) :
    ∃ d > (0 : ℝ), ∀ {l : ℕ}, k < l → ∀ {C : Bool → Set E} {S₀ Outer : Set E}
      {m₀ : BoundaryMatching C S₀ (terminal s k)}
      {m₁ : BoundaryMatching C (terminal s k) (terminal s l)},
      PhysicalWitness C m₀ m₁ Outer →
      ∀ x ∈ terminal s k ∩ face C, ∀ {δ τ : ℝ}, 0 ≤ τ →
        dist (m₁.boundary false x) x + τ/2 < δ → d < δ := by
  obtain ⟨d,hd,lower⟩ := matched_rim_floor ha s k H
  refine ⟨d,hd,?_⟩
  intro l hl C S₀ Outer m₀ m₁ physical x hx δ τ hτ test
  have gap := (lower hl physical x hx).1
  linarith

/-- Each joined support pays at least the matched endpoint's cost in
both coordinates. At the target, the inverse is evaluated at the
prescribed image and returns the same source endpoint. -/
theorem joined_endpoint_cost_floor {H : E ≃ₜ E} {W P X Y A B₀ B₁ : Set E}
    {φ f : E → E} (j : BingJoinedAdjacentPatches.Joined H W P X Y A B₀ B₁ φ f)
    {x : E} (hx : x ∈ W) (hX : x ∈ X) {d : ℝ}
    (physical : d ≤ dist (φ x) x) (inverse : d ≤ dist (H.symm (φ x)) (H.symm x)) :
    d ≤ dist (f x) x ∧
    d ≤ dist (H.symm (Function.invFunOn f W (φ x))) (H.symm (φ x)) ∧
    d ≤ diam A ∧ d ≤ diam (H.symm '' A) ∧
    d ≤ diam B₀ ∧ d ≤ diam (H.symm '' B₀) ∧
    d ≤ diam B₁ ∧ d ≤ diam (H.symm '' B₁) := by
  have move : f x = φ x := j.left.agrees hX
  have yW : φ x ∈ W := move ▸ j.joint.face_pl.bijOn.mapsTo hx
  have back : Function.invFunOn f W (φ x) = x := by
    rw [← move]
    exact j.joint.face_pl.bijOn.invOn_invFunOn.1 hx
  have fw : d ≤ dist (f x) x := move.symm ▸ physical
  have bw : d ≤ dist (H.symm (Function.invFunOn f W (φ x))) (H.symm (φ x)) := by
    rw [back,dist_comm]
    exact inverse
  have invAtX : d ≤ dist (H.symm x) (H.symm (f x)) := by
    rw [move,dist_comm]
    exact inverse
  have left := j.left.displacement_le H hx
  have right := j.right.displacement_le H hx
  exact ⟨fw,bw,fw.trans (j.cost.1 x hx),bw.trans (j.cost.2 (φ x) yW),
    fw.trans left.1,invAtX.trans left.2,fw.trans right.1,invAtX.trans right.2⟩

end RauzyN4.BingActualMatchedEndpointFloor
