import RauzyN4.FrozenRelativeInnerCoreGoal

/-! Internal surgery stays in a prescribed CLOSED carrier. The thickening
is constructed in Euclidean space but lies in the original core. Retyping
changes no point, prism, cut, restoration or original inclusion map. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.RelativeInteriorRetarget
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {N:Geometry.SimplicialComplex ℝ E}[Finite N.faces]{D U V:Set E}{r:(Fin 3→ℝ)→E}

def retarget (d:InteriorCompressionGoal.ActualInteriorCompressionData N D V r)
    (hNU:N.space⊆U) : InteriorCompressionGoal.ActualInteriorCompressionData N D U r where
  ball := d.ball
  wall := d.wall
  prism := d.prism
  cut := d.cut
  finite_faces := d.finite_faces
  manifold := d.manifold
  ball_isPLBall := d.ball_isPLBall
  ball_in_core := d.ball_in_core
  ball_in_open := d.ball_in_core.trans hNU
  disk_in_ball := d.disk_in_ball
  interior_ball_in_core := d.interior_ball_in_core
  disk_off_boundary_interior := d.disk_off_boundary_interior
  disk_ball_boundary := d.disk_ball_boundary
  boundary_trace := d.boundary_trace
  wall_in_ball_boundary := d.wall_in_ball_boundary
  prism_homeomorph := d.prism_homeomorph
  central_disk := d.central_disk
  wall_eq := d.wall_eq
  cut_eq := d.cut_eq
  cut_in_core := d.cut_in_core
  cut_in_open := d.cut_in_core.trans hNU
  cut_compact := d.cut_compact
  restoration := d.restoration
  intersection_eq := d.intersection_eq
  frontier_eq := d.frontier_eq
  finite_components := d.finite_components
  at_most_two_components := d.at_most_two_components
  component_retraction := d.component_retraction

theorem same_ball (d:InteriorCompressionGoal.ActualInteriorCompressionData N D V r)(hNU:N.space⊆U) :
    (retarget d hNU).ball=d.ball:=rfl
theorem same_cut (d:InteriorCompressionGoal.ActualInteriorCompressionData N D V r)(hNU:N.space⊆U) :
    (retarget d hNU).cut=d.cut:=rfl
theorem reconstruction (d:InteriorCompressionGoal.ActualInteriorCompressionData N D V r)
    (hNU:N.space⊆U)(hc:IsConnected N.space) :
    HandleReconstructionGoal.SeparatingConclusion (retarget d hNU) ∧
      HandleReconstructionGoal.NonseparatingConclusion (retarget d hNU) :=
  HandleReconstructionCertified.original_frozen_goal N hc D U r (retarget d hNU)

end RauzyN4.RelativeInteriorRetarget
