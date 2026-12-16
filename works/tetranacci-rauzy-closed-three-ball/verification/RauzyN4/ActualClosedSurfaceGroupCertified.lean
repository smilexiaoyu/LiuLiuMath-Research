import RauzyN4.PositiveBoundaryExclusion
import RauzyN4.AllClosedSurfaceGroupsCertified

/-! The actual CLOSED surface theorem: positive-boundary normal forms are
now rigorously excluded on the same original space. No general positive-
boundary group computation or compactification assumption is used. -/
noncomputable section
open Set Topology
open scoped Manifold ContinuousMap
open DifferentialGeometry.Topology
open LeanEval.Topology.ClassificationOfSurfaces
namespace RauzyN4.ActualClosedSurfaceGroups
open UnpairedBoundaryObstruction PositiveBoundaryExclusion
open CanonicalSurfaceGroupReduction StandardSurfaceModels
open EndImageFillingGoal CompletionBoundarySurfaceGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- Exact topological models corresponding to the already verified algebraic kinds. -/
def ClosedModelSpace : Kind → Type
  | .sphere => SphereRepresentative
  | .projective => Quot (NonOrientableRel 1 0)
  | .orientable g => Quot (OrientableRel (g+1) 0)
  | .nonorientable g => Quot (NonOrientableRel (g+2) 0)
instance modelTopology (k : Kind) : TopologicalSpace (ClosedModelSpace k) := by
  cases k <;> dsimp only [ClosedModelSpace] <;> infer_instance

section Actual
variable (S : Type*) [TopologicalSpace S] [T2Space S]
  [ChartedSpace Plane2 S] [CompactSpace S] [ConnectedSpace S]

/-- The original classification is strengthened by a separately proved
raw-boundary obstruction; the input surface and its topology never change. -/
theorem actual_closed_topological_model :
    ∃ k : Kind, Nonempty (S ≃ₜ ClosedModelSpace k) := by
  rcases ActualSurfaceNormalForm.original_classification S with hs | ⟨p,n,ho|hn⟩
  · exact ⟨.sphere,hs⟩
  · obtain ⟨ha,⟨e⟩⟩ := ho
    have he := orientable_boundary_parameter_zero S p n e
    subst n
    have hp : 0<p := by omega
    cases p with
    | zero => omega
    | succ g => exact ⟨.orientable g,⟨e⟩⟩
  · obtain ⟨hp,⟨e⟩⟩ := hn
    have he := nonorientable_boundary_parameter_zero S p n e
    subst n
    cases p with
    | zero => omega
    | succ q =>
      cases q with
      | zero => exact ⟨.projective,⟨e⟩⟩
      | succ g => exact ⟨.nonorientable g,⟨e⟩⟩

def modelKind : Kind := Classical.choose (actual_closed_topological_model S)
def modelHomeomorph : S ≃ₜ ClosedModelSpace (modelKind S) :=
  Classical.choice (Classical.choose_spec (actual_closed_topological_model S))

theorem original_point_roundtrip (s : S) :
    (modelHomeomorph S).symm (modelHomeomorph S s)=s := (modelHomeomorph S).symm_apply_apply s

def geometricGroupEquiv (s : S) :
    FundamentalGroup S s ≃* FundamentalGroup (ClosedModelSpace (modelKind S)) (modelHomeomorph S s) :=
  fundamentalGroupMulEquivOfHomotopyEquiv (modelHomeomorph S).toHomotopyEquiv
    s (modelHomeomorph S s) rfl

theorem geometricGroupEquiv_is_original_map (s : S) :
    (geometricGroupEquiv S s).toMonoidHom =
      FundamentalGroup.map (modelHomeomorph S : C(S,ClosedModelSpace (modelKind S))) s := by
  ext g
  change FundamentalGroup.mapOfEq (modelHomeomorph S : C(S,ClosedModelSpace (modelKind S))) rfl g = _
  rw [FundamentalGroup.mapOfEq_apply]
  induction g using Path.Homotopic.Quotient.ind with
  | mk q => rfl

end Actual

/-- The exact standard groups are reached at EVERY point of each actual
closed model; the center-to-point change uses a real path in that model. -/
def modelGroupEquiv (k : Kind) (x : ClosedModelSpace k) :
    FundamentalGroup (ClosedModelSpace k) x ≃* GroupOf k := by
  cases k with
  | sphere =>
    change FundamentalGroup SphereRepresentative x ≃* PUnit
    letI := ActualSurfaceNormalForm.sphere_pi1_subsingleton x
    exact MulEquiv.ofBijective (1 : FundamentalGroup SphereRepresentative x →* PUnit)
      ⟨fun a b _ => Subsingleton.elim a b,fun y => ⟨1,Subsingleton.elim _ _⟩⟩
  | projective =>
    change FundamentalGroup (Quot (NonOrientableRel 1 0)) x ≃* Projective
    letI := disk_quotient_pathConnected (NonOrientableRel 1 0)
    exact (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (X := Quot (NonOrientableRel 1 0)) x (nonorientableCenter 1 0)).trans
      ProjectiveActualPi1.originalGroupEquiv
  | orientable g =>
    change FundamentalGroup (Quot (OrientableRel (g+1) 0)) x ≃* StandardSurfaceModels.Orientable g
    letI := disk_quotient_pathConnected (OrientableRel (g+1) 0)
    exact (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (X := Quot (OrientableRel (g+1) 0)) x (orientableCenter (g+1) 0)).trans
      (AllClosedSurfaceGroups.orientableGroupEquiv (g+1) (by omega))
  | nonorientable g =>
    change FundamentalGroup (Quot (NonOrientableRel (g+2) 0)) x ≃* StandardSurfaceModels.Nonorientable g
    letI := disk_quotient_pathConnected (NonOrientableRel (g+2) 0)
    exact (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (X := Quot (NonOrientableRel (g+2) 0)) x (nonorientableCenter (g+2) 0)).trans
      (AllClosedSurfaceGroups.nonorientableGroupEquiv (g+2) (by omega))

section Actual
variable (S : Type*) [TopologicalSpace S] [T2Space S]
  [ChartedSpace Plane2 S] [CompactSpace S] [ConnectedSpace S]

def originalGroupEquiv (s : S) : FundamentalGroup S s ≃* GroupOf (modelKind S) :=
  (geometricGroupEquiv S s).trans (modelGroupEquiv (modelKind S) (modelHomeomorph S s))

/-- The exact diagram is quantified on every original fundamental-group element. -/
theorem originalGroupEquiv_evaluation (s : S) (g : FundamentalGroup S s) :
    originalGroupEquiv S s g = modelGroupEquiv (modelKind S) (modelHomeomorph S s)
      (FundamentalGroup.map (modelHomeomorph S : C(S,ClosedModelSpace (modelKind S))) s g) := by
  change modelGroupEquiv _ _ (geometricGroupEquiv S s g) = _
  exact congrArg (modelGroupEquiv _ _)
    (congrArg (fun f : FundamentalGroup S s →* FundamentalGroup
      (ClosedModelSpace (modelKind S)) (modelHomeomorph S s) => f g)
      (geometricGroupEquiv_is_original_map S s))

theorem actual_closed_presentation (s : S) :
    ∃ k : Kind, Nonempty (FundamentalGroup S s ≃* GroupOf k) :=
  ⟨modelKind S,⟨originalGroupEquiv S s⟩⟩

/-- No finitely generated qualifier: ALL subgroups are controlled. -/
theorem actual_noPerfect_subgroups (s : S) : NoPerfectSubgroups (FundamentalGroup S s) :=
  FreeKernelPerfectExclusion.noPerfect_of_injective (originalGroupEquiv S s).toMonoidHom
    (originalGroupEquiv S s).injective (every_standard_model_noPerfect (modelKind S))

theorem actual_perfect_map_trivial (s : S) (P : Type*) [Group P]
    (hP : commutator P = ⊤) (f : P →* FundamentalGroup S s) : f=1 :=
  OriginalKernelImageDetection.perfect_hom_eq_one hP (actual_noPerfect_subgroups S s) f

end Actual

/-- The OLD literal project obligation is now a theorem, without either
a positive-boundary principle or an assumed parameter-zero classification. -/
theorem original_closed_surface_presentation_goal :
    OriginalSurfaceModelGoal.ClosedSurfacePresentationPrinciple := by
  intro S _ _ _ _ _ _ _ s
  exact actual_closed_presentation S s

theorem original_closed_surface_group_goal :
    OriginalM1TwoObligationsGoal.ClosedSurfaceGroupPrinciple := by
  intro S _ _ _ _ _ _ _ s
  exact actual_noPerfect_subgroups S s

/-- Only the independent ACTUAL terminal compactification remains as a
general geometric input to the previously accepted collarless M1 bridge. -/
theorem original_M1_of_terminal_completion
    (ht : CapTreeCompletion.TerminalCompletion) : OriginalTwoSidedM1 :=
  OriginalM1TwoObligations.original_frozen_goal ht original_closed_surface_group_goal

theorem original_global_filling_of_terminal_completion
    (ht : CapTreeCompletion.TerminalCompletion) :
    GlobalComplementULCGoal.OriginalComplementOneULC :=
  GlobalComplementULC.original_complement_of_two_obligations ht original_closed_surface_group_goal

end RauzyN4.ActualClosedSurfaceGroups
