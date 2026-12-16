import RauzyN4.FrozenExteriorHandleGoal
import RauzyN4.ExteriorHandleUnionGeometry
import RauzyN4.ExteriorHandleBoundary
import RauzyN4.ExteriorHandlePi1
import RauzyN4.ExteriorHandleCentralMeridian
import RauzyN4.ExteriorHandleAmbientMaps

/-! The local exterior compression step in the original ambient space.
The genuine disk input is thickened by the previously accepted theorem.
The new link proof, exact boundary calculation and relative deformation then
pay the geometric and fundamental-group conclusions of the frozen goal.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ExteriorHandleCertified

set_option autoImplicit false
set_option Elab.async false

local instance closedCellTopology (n : ℕ) : TopologicalSpace (ClosedCell n) := by
  unfold ClosedCell
  infer_instance

local instance closedCellCoe (n : ℕ) : CoeOut (ClosedCell n) (EuclideanSpace ℝ (Fin n)) := by
  unfold ClosedCell
  exact ⟨Subtype.val⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- All conclusions are constructed from the original disk; the whole-core
intersection, manifold union, retraction and exact kernel are not premises. -/
theorem actual_exterior_handle
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (hNc : IsConnected N.space)
    (hdim : Module.finrank ℝ E = 3)
    (c : ConnectedComponents (boundaryComplex 3 N).space)
    (D U : Set E) (r : (Fin 3 → ℝ) → E)
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D)
    (hDN : D ∩ N.space = r '' stdSimplexBoundary 2)
    (hboundary : r '' stdSimplexBoundary 2 ⊆
      (connectedComponentComplex (boundaryComplex 3 N) c).space)
    (hU : IsOpen U) (hDU : D ⊆ U) (hNU : N.space ⊆ U) :
    Nonempty (ExteriorHandleGoal.ActualExteriorHandleData N D U r) := by
  obtain ⟨B, W, f, ρ, hB, hBU, hDB, _, _, hBN, hWN, hWB, _, hf, hcenter, hW, _, _⟩ :=
    ExteriorCompressionGeometry.exists_exterior_disk_thickening_at_boundary_component
      N hN hdim c hr hDN hboundary hU hDU
  obtain ⟨R, hRfin, hR, hRspace⟩ :=
    ExteriorHandleUnionGeometry.exists_isCombinatorialManifoldWithBoundary_space_union_exterior_prism
      N hN hdim hB hBN hWN hWB hf hW
  letI : Finite R.faces := hRfin.to_subtype
  letI : PathConnectedSpace N.space := isPathConnected_iff_pathConnectedSpace.mp
    (SimplicialComplex.isPathConnected_geometricSpace N hNc)
  let e := ExteriorHandlePi1.simplexPrismHomeomorph hf
  let C := ExteriorHandlePi1.prismCap e
  let ec := ExteriorHandlePi1.prismCapHomeomorph e
  have hC : IsClosed C := ExteriorHandlePi1.isClosed_prismCap e
  have hw : ∀ p : ExteriorHandlePi1.HandlePrism, (e p : E) ∈ N.space ↔
      ‖(p.2 : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
    ExteriorHandlePi1.simplexPrism_mem_core_iff hf hBN hW
  have hcb : ∀ d : ClosedCell 2, (ec d : E) ∈ N.space ↔
      ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
    ExteriorHandlePi1.prismCap_boundary e hw
  let L := attachedTwoCellBoundaryFreeLoop ec (isPolyhedron_space N).isClosed hC hcb
  refine ⟨{
    ball := B
    wall := W
    cap := C
    prism := f
    complex := R
    finite_faces := hRfin
    union_eq := hRspace
    manifold := hR
    compact := (isPolyhedron_space N).isCompact.union hB.isPolyhedron.isCompact
    connected := ExteriorHandlePi1.isConnected_actual_thickening_union hNc hB hBN hW
    ball_isPLBall := hB
    ball_inside := hBU
    disk_inside := hDB
    union_inside := union_subset hNU hBU
    intersection_eq := hBN
    wall_in_core_boundary := hWN
    wall_in_ball_boundary := hWB
    prism_homeomorph := hf
    central_disk := hcenter
    wall_eq := hW
    frontier_eq := ExteriorHandleBoundary.frontier_union_of_exterior_prism
      N R hN hR hdim hB hBN hWN hf hW hRspace
    cap_eq := ExteriorHandlePi1.prismCap_simplexPrismHomeomorph_eq_lowerCap hf
    cap_closed := hC
    cap_homeomorph := ec
    cap_trace := hcb
    loop := L
    loop_eq := rfl
    loop_in_cap_wall := ?_
    surjective := ?_
    kernel := ?_
    commutes := ?_
  }⟩
  · intro θ
    have hc := attachedTwoCellBoundaryFreeLoop_mem_attached_cell
      ec (isPolyhedron_space N).isClosed hC hcb θ
    exact ⟨hc, hBN.subset ⟨ExteriorHandlePi1.prismCap_subset e hc, (L θ).property⟩⟩
  · intro b
    exact ExteriorHandlePi1.surjective_actual_handle_inclusion e
      (isPolyhedron_space N).isClosed hB.isPolyhedron.isClosed hw b
  · intro b q
    exact ExteriorHandlePi1.ker_actual_handle_inclusion_eq_normalClosure_cap_meridian
      e (isPolyhedron_space N).isClosed hB.isPolyhedron.isClosed hw b q
  · intro hNU' b
    exact ExteriorHandlePi1.actual_handle_inclusion_comp hNU' hBU b

/-- The independently stated original-disk goal, with no added hypotheses. -/
theorem original_frozen_goal : ExteriorHandleGoal.FrozenExteriorHandleGoal (E := E) := by
  intro N instN hN hNc hdim c D U r hr hDN hboundary hU hDU hNU
  exact actual_exterior_handle N hN hNc hdim c D U r hr hDN hboundary hU hDU hNU

end RauzyN4.ExteriorHandleCertified
