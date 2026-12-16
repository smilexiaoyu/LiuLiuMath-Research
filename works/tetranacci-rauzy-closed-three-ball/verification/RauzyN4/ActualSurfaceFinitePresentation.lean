import RauzyN4.ActualClosedSurfaceGroupCertified
import RauzyN4.OriginalSurfaceEssentiality
import DifferentialGeometry.Topology.PiecewiseLinear.VertexChart
import Mathlib.GroupTheory.FinitelyPresentedGroup

/-!
Finite presentations of the actual closed surface groups.  The standard
presentations and their faithful identifications with the original topology
have already been proved.  This file pays the Group.IsFinitelyPresented
interface and transports it back to each actual original end surface.
-/
noncomputable section
open Set Topology Classical
open scoped Manifold ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open LeanEval.Topology.ClassificationOfSurfaces

namespace RauzyN4.ActualSurfaceFinitePresentation

open StandardSurfaceModels EndImageFillingGoal CompletionBoundarySurfaceGoal
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalIncompressibleEndSurfaces
open OriginalSurfaceEssentiality ObstructedEssentialEndGoal

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- All four standard model kinds have genuine finite presentations. -/
instance standard_model_fp (k : Kind) : Group.IsFinitelyPresented (GroupOf k) := by
  cases k with
  | sphere =>
      change Group.IsFinitelyPresented PUnit
      infer_instance
  | projective =>
      change Group.IsFinitelyPresented Projective
      infer_instance
  | orientable g =>
      exact Group.IsFinitelyPresented.equiv (ClosedStandardReindex.orientable g)
  | nonorientable g =>
      exact Group.IsFinitelyPresented.equiv (ClosedStandardReindex.nonorientable g)

/-- Finite presentation is obtained at every original basepoint through the
already proved faithful actual group equivalence. -/
theorem actual_closed_surface_fp (S : Type*) [TopologicalSpace S] [T2Space S]
    [ChartedSpace Plane2 S] [CompactSpace S] [ConnectedSpace S] (s : S) :
    Group.IsFinitelyPresented (FundamentalGroup S s) :=
  Group.IsFinitelyPresented.equiv (ActualClosedSurfaceGroups.originalGroupEquiv S s).symm

/-- The finite combinatorial surface itself supplies its compactness and atlas;
no topological surface identification is passed as an extra hypothesis. -/
theorem finite_pl_surface_fp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifold 2 L) (hc : IsConnected L.space) (b : L.space) :
    Group.IsFinitelyPresented (FundamentalGroup L.space b) := by
  letI : CompactSpace L.space :=
    isCompact_iff_compactSpace.mp (isPolyhedron_space L).isCompact
  letI : ConnectedSpace L.space := isConnected_iff_connectedSpace.mp hc
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 2)) L.space :=
    combinatorialChartedSpace L hL
  exact actual_closed_surface_fp L.space b

variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}

/-- The original selected end surface, at every actual original basepoint. -/
theorem original_surface_fp (C : EndSurfaceCore O hO p) (i : Index O)
    (b : surface C i) :
    Group.IsFinitelyPresented (FundamentalGroup (surface C i) b) := by
  let L := surfaceComplex C i
  let e : L.space ≃ₜ surface C i := surfaceHomeomorph C i
  letI : Group.IsFinitelyPresented (FundamentalGroup L.space (e.symm b)) :=
    finite_pl_surface_fp L (surface_manifold C i) (surface_connected C i) (e.symm b)
  exact Group.IsFinitelyPresented.equiv
    (fundamentalGroupMulEquivOfHomotopyEquiv e.toHomotopyEquiv
      (e.symm b) b (e.apply_symm_apply b))

end RauzyN4.ActualSurfaceFinitePresentation
