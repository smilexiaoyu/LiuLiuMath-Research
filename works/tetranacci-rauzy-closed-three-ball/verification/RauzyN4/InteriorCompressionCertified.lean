import RauzyN4.FrozenInteriorCompressionGoal
import RauzyN4.InteriorCompressionCutGeometry
import RauzyN4.InteriorCompressionEuler
import RauzyN4.InteriorCutComponents
import RauzyN4.InteriorHandlePi1

/-! The actual interior-compression step, assembled from the original proper
disk.  Thickening, the literal cut, its cap intersection, its component bound,
and continuous retractions of all cut components are proved internally.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.InteriorCompressionCertified

set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- From a supplied genuine proper interior disk, construct the real cut
and prove all geometric and original-map conclusions of the frozen goal. -/
theorem actual_interior_compression
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (hNc : IsConnected N.space)
    (hdim : Module.finrank ℝ E = 3)
    (c : ConnectedComponents (boundaryComplex 3 N).space)
    (D U : Set E) (r : (Fin 3 → ℝ) → E)
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D)
    (hDN : D ⊆ N.space)
    (hDfront : D ∩ frontier N.space = r '' stdSimplexBoundary 2)
    (hboundary : r '' stdSimplexBoundary 2 ⊆
      (connectedComponentComplex (boundaryComplex 3 N) c).space)
    (hU : IsOpen U) (hNU : N.space ⊆ U) :
    Nonempty (InteriorCompressionGoal.ActualInteriorCompressionData N D U r) := by
  obtain ⟨B, W, f, ρ, hB, hBU, hBN, hDB, hinside, hDinside, hDbdB,
      htrace, _, hWfront, _, hf, hcenter, hW, _, _⟩ :=
    InteriorCompressionGeometry.exists_interior_disk_thickening_at_boundary_component
      N hN hdim c hr hDN hDfront hboundary hU (hDN.trans hNU)
  obtain ⟨R, hRfin, hR, hRspace, hRN, hunion, hinter, hboundaryR⟩ :=
    InteriorCompressionGeometry.exists_actual_interior_prism_cut
      N hN hdim hB hBN htrace hf hW
  letI : Finite R.faces := hRfin.to_subtype
  obtain ⟨c₀, c₁, _, _, hall⟩ :=
    InteriorCutComponents.exists_two_components_of_actual_prism
      R hNc hunion.symm hf hinter
  refine ⟨{
    ball := B
    wall := W
    prism := f
    cut := R
    finite_faces := hRfin
    manifold := hR
    ball_isPLBall := hB
    ball_in_core := hBN
    ball_in_open := hBU
    disk_in_ball := hDB
    interior_ball_in_core := hinside
    disk_off_boundary_interior := hDinside
    disk_ball_boundary := hDbdB
    boundary_trace := htrace
    wall_in_ball_boundary := hWfront
    prism_homeomorph := hf
    central_disk := hcenter
    wall_eq := hW
    cut_eq := hRspace
    cut_in_core := hRN
    cut_in_open := hRN.trans hNU
    cut_compact := (isPolyhedron_space R).isCompact
    restoration := hunion
    intersection_eq := hinter
    frontier_eq := hboundaryR
    finite_components := finite_connectedComponents_space R
    at_most_two_components := ⟨c₀, c₁, hall⟩
    component_retraction := ?_
  }⟩
  intro k
  exact InteriorHandlePi1.actual_cut_component_retraction
    N R hRfin hf hunion hinter k

/-- The independently frozen target, with exactly its original inputs. -/
theorem original_frozen_goal :
    InteriorCompressionGoal.FrozenInteriorCompressionGoal (E := E) := by
  intro N instN hN hNc hdim c D U r hr hDN hDfront hboundary hU hNU
  exact actual_interior_compression N hN hNc hdim c D U r
    hr hDN hDfront hboundary hU hNU

/-- Every actual output retains the exact Euler change of the original core
and of its complete boundary, including the separating case. -/
theorem actual_output_euler_change
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N)
    {D U : Set E} {r : (Fin 3 → ℝ) → E}
    (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r) :
    letI : Finite d.cut.faces := d.finite_faces.to_subtype
    eulerChar d.cut = eulerChar N + 1 ∧
      eulerChar (boundaryComplex 3 d.cut) =
        eulerChar (boundaryComplex 3 N) + 2 := by
  letI : Finite d.cut.faces := d.finite_faces.to_subtype
  exact ⟨InteriorCompressionGeometry.eulerChar_cut_eq_add_one N d.cut
      d.ball_isPLBall d.prism_homeomorph d.restoration d.intersection_eq,
    InteriorCompressionGeometry.boundary_eulerChar_cut_eq_add_two N d.cut
      hN d.manifold d.ball_isPLBall d.prism_homeomorph d.restoration d.intersection_eq⟩

end RauzyN4.InteriorCompressionCertified
