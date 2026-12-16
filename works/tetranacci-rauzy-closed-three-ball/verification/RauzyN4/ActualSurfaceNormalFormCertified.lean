import N4SurfacePort.ClassificationOfSurfaces.EvalStatement
import RauzyN4.FrozenActualSurfaceNormalFormGoal
import RauzyN4.ActualSurfaceGeometryCertified
import DifferentialGeometry.Topology.FundamentalGroup.Sphere

/- BEGIN EXACT PART ActualSurfaceNormalFormGeometry -/

/-! Exact original C0 surfaces now have canonical TOPOLOGICAL normal forms.
The map of based fundamental groups is the map of the produced homeomorphism.
No identification with the already proved abstract standard GROUPS is assumed. -/
noncomputable section
open Set Topology
open scoped Manifold ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.ActualSurfaceNormalForm
open LeanEval.Topology.ClassificationOfSurfaces
open ActualSurfaceNormalFormGoal EndImageFillingGoal
open CompletionBoundarySurfaceGoal CompletionGluing CompletionBoundaryCharts
open CompletionBoundaryDecompositionGoal ActualCompletionBoundaryComponents
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

/-- Finite normalization gives the exact disk quotients, not an incidence model. -/
theorem finite_polygon_model (P : FiniteCyclicPresentation)
    (hv : P.IsSurfaceValid) (hc : P.IsConnected) :
    Nonempty (Model (P.PolygonalRealization hv)) := by
  rcases P.hasEvalRepresentative hv hc with hs | ⟨p,n,h⟩
  · obtain ⟨e⟩ := hs
    exact ⟨⟨.sphere,True.intro,e⟩⟩
  · rcases h with ⟨ha,⟨e⟩⟩ | ⟨ha,⟨e⟩⟩
    · exact ⟨⟨.orientable p n,ha,e⟩⟩
    · exact ⟨⟨.nonOrientable p n,ha,e⟩⟩

section Actual
variable (S : Type*) [TopologicalSpace S] [T2Space S]
  [ChartedSpace ActualSurfaceNormalFormGoal.Plane S] [CompactSpace S] [ConnectedSpace S]

/-- The earlier actual finite-model producer is reused without an added hypothesis. -/
def model : Model S := by
  let P := ActualSurfacePolygonModel.presentation S
  let hv := ActualSurfacePolygonModel.presentation_valid S
  let hc := ActualSurfacePolygonModel.presentation_connected S
  let m := Classical.choice (finite_polygon_model P hv hc)
  exact ⟨m.kind,m.admissible,(ActualSurfacePolygonModel.originalHomeomorph S).symm.trans
    m.homeomorph⟩

theorem original_classification :
    Nonempty (S ≃ₜ SphereRepresentative) ∨
      ∃ p n : ℕ,
        ((1 ≤ p ∨ 1 ≤ n) ∧ Nonempty (S ≃ₜ Quot (OrientableRel p n))) ∨
        (1 ≤ p ∧ Nonempty (S ≃ₜ Quot (NonOrientableRel p n))) := by
  letI := ActualSurfaceHalfAtlas.halfAtlas S
  exact classification_of_surfaces S

theorem original_point_roundtrip (s : S) :
    (model S).homeomorph.symm ((model S).homeomorph s) = s :=
  (model S).homeomorph.symm_apply_apply s

/-- Same actual source basepoint, target exactly its geometric image. -/
def basedGroupEquiv (s : S) :
    FundamentalGroup S s ≃* FundamentalGroup (ModelSpace (model S).kind)
      ((model S).homeomorph s) :=
  fundamentalGroupMulEquivOfHomotopyEquiv (model S).homeomorph.toHomotopyEquiv
    s ((model S).homeomorph s) rfl

theorem basedGroupEquiv_is_original_map (s : S) :
    (basedGroupEquiv S s).toMonoidHom =
      FundamentalGroup.map ((model S).homeomorph : C(S,ModelSpace (model S).kind)) s := by
  ext g
  change FundamentalGroup.mapOfEq ((model S).homeomorph :
    C(S,ModelSpace (model S).kind)) rfl g = _
  rw [FundamentalGroup.mapOfEq_apply]
  induction g using Path.Homotopic.Quotient.ind with
  | mk q => rfl

/-- Each entire parameterized loop is transported by this literal map. -/
theorem basedGroupEquiv_loop (s : S) (q : Path s s) :
    basedGroupEquiv S s (Path.Homotopic.Quotient.mk q) =
      Path.Homotopic.Quotient.mk (q.map (model S).homeomorph.continuous) := by
  have h := congrArg (fun f => f (Path.Homotopic.Quotient.mk q))
    (basedGroupEquiv_is_original_map S s)
  exact h

theorem noPerfect_iff_canonical (s : S) :
    NoPerfectSubgroups (FundamentalGroup S s) ↔
      NoPerfectSubgroups (FundamentalGroup (ModelSpace (model S).kind)
        ((model S).homeomorph s)) := by
  let e := basedGroupEquiv S s
  exact ⟨fun h => FreeKernelPerfectExclusion.noPerfect_of_injective
      e.symm.toMonoidHom e.symm.injective h,
    fun h => FreeKernelPerfectExclusion.noPerfect_of_injective e.toMonoidHom e.injective h⟩

/-- All target groups and representations, with the original geometric pi1 map. -/
def representationEquiv (s : S) (G : Type*) [Group G] :
    (FundamentalGroup S s →* G) ≃
      (FundamentalGroup (ModelSpace (model S).kind) ((model S).homeomorph s) →* G) where
  toFun rho := rho.comp (basedGroupEquiv S s).symm.toMonoidHom
  invFun rho := rho.comp (basedGroupEquiv S s).toMonoidHom
  left_inv rho := by ext g; simp
  right_inv rho := by ext g; simp

theorem representation_evaluation (s : S) (G : Type*) [Group G]
    (rho : FundamentalGroup S s →* G) (g : FundamentalGroup S s) :
    representationEquiv S s G rho (basedGroupEquiv S s g) = rho g := by
  change rho ((basedGroupEquiv S s).symm (basedGroupEquiv S s g)) = rho g
  rw [MulEquiv.symm_apply_apply]

end Actual

theorem original_frozen_goal : FrozenActualC0NormalForm := by
  intro S _ _ _ _ _
  exact original_classification S

/-- The sphere representative is fully paid, for every actual basepoint. -/
theorem sphere_pi1_subsingleton (s : SphereRepresentative) :
    Subsingleton (FundamentalGroup SphereRepresentative s) := by
  infer_instance

theorem sphere_noPerfect (s : SphereRepresentative) :
    NoPerfectSubgroups (FundamentalGroup SphereRepresentative s) := by
  letI := sphere_pi1_subsingleton s
  exact OriginalKernelImageDetection.noPerfectSubgroups_of_solvable _

section Components
variable {X : Type} [TopologicalSpace X] (c : Completion X)
  (bc : BoundaryCharts halfInterior c) (i : ComponentIndex c)

/-- Each actual component of the GIVEN completion, not an invented surface. -/
def componentModel : Model ↥(componentSet c i) := by
  letI := componentAtlas c bc i
  have h := component_surface c bc i
  letI := h.1
  letI := h.2.1
  letI := h.2.2.1
  letI := h.2.2.2
  exact model ↥(componentSet c i)

theorem component_original_point (s : ↥(componentSet c i)) :
    (((componentModel c bc i).homeomorph.symm
      ((componentModel c bc i).homeomorph s)).val : c.Carrier) = (s.val : c.Carrier) := by
  rw [Homeomorph.symm_apply_apply]

def componentBasedEquiv (s : ↥(componentSet c i)) :
    FundamentalGroup ↥(componentSet c i) s ≃*
      FundamentalGroup (ModelSpace (componentModel c bc i).kind)
        ((componentModel c bc i).homeomorph s) :=
  fundamentalGroupMulEquivOfHomotopyEquiv
    (componentModel c bc i).homeomorph.toHomotopyEquiv s
    ((componentModel c bc i).homeomorph s) rfl

theorem componentBasedEquiv_is_original_map (s : ↥(componentSet c i)) :
    (componentBasedEquiv c bc i s).toMonoidHom =
      FundamentalGroup.map ((componentModel c bc i).homeomorph :
        C(↥(componentSet c i),ModelSpace (componentModel c bc i).kind)) s := by
  ext g
  change FundamentalGroup.mapOfEq ((componentModel c bc i).homeomorph :
    C(↥(componentSet c i),ModelSpace (componentModel c bc i).kind)) rfl g = _
  rw [FundamentalGroup.mapOfEq_apply]
  induction g using Path.Homotopic.Quotient.ind with
  | mk q => rfl

theorem component_noPerfect_iff_canonical (s : ↥(componentSet c i)) :
    NoPerfectSubgroups (FundamentalGroup ↥(componentSet c i) s) ↔
      NoPerfectSubgroups (FundamentalGroup (ModelSpace (componentModel c bc i).kind)
        ((componentModel c bc i).homeomorph s)) := by
  let e := componentBasedEquiv c bc i s
  exact ⟨fun h => FreeKernelPerfectExclusion.noPerfect_of_injective
      e.symm.toMonoidHom e.symm.injective h,
    fun h => FreeKernelPerfectExclusion.noPerfect_of_injective e.toMonoidHom e.injective h⟩

end Components
end RauzyN4.ActualSurfaceNormalForm
end -- original file-level noncomputable section
/- END EXACT PART ActualSurfaceNormalFormGeometry -/

/- BEGIN EXACT PART CanonicalSurfaceGroupReduction -/

/-! Exact reduction of the remaining arbitrary finite-polygon group problem
 to TWO explicitly defined disk-quotient families at a fixed geometric point.
 No canonical quotient pi1 is identified with a presented group in this file. -/
noncomputable section
open Set Topology
open scoped Manifold ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.CanonicalSurfaceGroupReduction
open LeanEval.Topology.ClassificationOfSurfaces
open ActualSurfaceNormalFormGoal ActualSurfaceNormalForm EndImageFillingGoal
open ActualFinitePolygonGroupReduction
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

def diskCenter : Complex.ClosedUnitDisc := ⟨0,by simp⟩
def orientableCenter (p n : ℕ) : Quot (OrientableRel p n) :=
  Quot.mk _ diskCenter
def nonorientableCenter (p n : ℕ) : Quot (NonOrientableRel p n) :=
  Quot.mk _ diskCenter

/-- The indexing parameters and fixed basepoint are explicit. This is the
remaining mathematical assertion, NOT a theorem or an assumed typeclass. -/
def CanonicalQuotientGroupPrinciple : Prop :=
  (∀ p n : ℕ, (1 ≤ p ∨ 1 ≤ n) →
    NoPerfectSubgroups (FundamentalGroup (Quot (OrientableRel p n))
      (orientableCenter p n))) ∧
  (∀ p n : ℕ, 1 ≤ p →
    NoPerfectSubgroups (FundamentalGroup (Quot (NonOrientableRel p n))
      (nonorientableCenter p n)))

/-- Path connectedness follows directly from the actual disk quotient map;
no surface classification, chart or group presentation is used. -/
theorem disk_quotient_pathConnected
    (R : Complex.ClosedUnitDisc → Complex.ClosedUnitDisc → Prop) :
    PathConnectedSpace (Quot R) := by
  letI : ContractibleSpace Complex.ClosedUnitDisc :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0,by simp⟩
  have hsurj : Function.Surjective (Quot.mk R) := by
    intro q
    induction q using Quot.inductionOn with
    | _ z => exact ⟨z,rfl⟩
  exact hsurj.pathConnectedSpace continuous_coinduced_rng

theorem orientable_at_all_points
    (h : CanonicalQuotientGroupPrinciple) (p n : ℕ) (ha : 1 ≤ p ∨ 1 ≤ n)
    (s : Quot (OrientableRel p n)) :
    NoPerfectSubgroups (FundamentalGroup (Quot (OrientableRel p n)) s) := by
  letI := disk_quotient_pathConnected (OrientableRel p n)
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected s (orientableCenter p n)
  exact FreeKernelPerfectExclusion.noPerfect_of_injective e.toMonoidHom e.injective
    (h.1 p n ha)

theorem nonorientable_at_all_points
    (h : CanonicalQuotientGroupPrinciple) (p n : ℕ) (ha : 1 ≤ p)
    (s : Quot (NonOrientableRel p n)) :
    NoPerfectSubgroups (FundamentalGroup (Quot (NonOrientableRel p n)) s) := by
  letI := disk_quotient_pathConnected (NonOrientableRel p n)
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected s (nonorientableCenter p n)
  exact FreeKernelPerfectExclusion.noPerfect_of_injective e.toMonoidHom e.injective
    (h.2 p n ha)

theorem canonical_at_all_points (h : CanonicalQuotientGroupPrinciple)
    (N : NormalForm) (ha : N.IsEvalAdmissible) (s : ModelSpace N) :
    NoPerfectSubgroups (FundamentalGroup (ModelSpace N) s) := by
  cases N with
  | sphere => exact sphere_noPerfect s
  | orientable p n => exact orientable_at_all_points h p n ha s
  | nonOrientable p n => exact nonorientable_at_all_points h p n ha s

/-- No arbitrary finite polygon or topology has to be supplied to a recognition
routine. Normalization and its genuine homeomorphism are already proved. -/
theorem finite_polygon_groups_of_canonical
    (h : CanonicalQuotientGroupPrinciple) : FinitePolygonGroupPrinciple := by
  intro P hv hc s
  obtain ⟨m⟩ := finite_polygon_model P hv hc
  let e := fundamentalGroupMulEquivOfHomotopyEquiv m.homeomorph.toHomotopyEquiv
    s (m.homeomorph s) rfl
  exact FreeKernelPerfectExclusion.noPerfect_of_injective e.toMonoidHom e.injective
    (canonical_at_all_points h m.kind m.admissible (m.homeomorph s))

/-- Conversely the exact canonical disk quotients are faithful finite polygon
realizations. Thus the new target is EQUIVALENT, not an unexplained stronger input. -/
theorem canonical_groups_of_finite_polygons
    (h : FinitePolygonGroupPrinciple) : CanonicalQuotientGroupPrinciple := by
  constructor
  · intro p n ha
    let N := NormalForm.orientable p n
    let e := NormalForm.canonicalOrientableRealizationHomeomorph ha
    let s := orientableCenter p n
    let E := fundamentalGroupMulEquivOfHomotopyEquiv e.toHomotopyEquiv
      (e.symm s) s (e.apply_symm_apply s)
    exact FreeKernelPerfectExclusion.noPerfect_of_injective E.symm.toMonoidHom
      E.symm.injective (h N.canonicalPresentation (N.canonicalPresentation_isSurfaceValid ha)
        N.canonicalPresentation_isConnected (e.symm s))
  · intro p n ha
    let N := NormalForm.nonOrientable p n
    let e := NormalForm.canonicalNonOrientableRealizationHomeomorph (p := p) (n := n) ha
    let s := nonorientableCenter p n
    let E := fundamentalGroupMulEquivOfHomotopyEquiv e.toHomotopyEquiv
      (e.symm s) s (e.apply_symm_apply s)
    exact FreeKernelPerfectExclusion.noPerfect_of_injective E.symm.toMonoidHom
      E.symm.injective (h N.canonicalPresentation (N.canonicalPresentation_isSurfaceValid ha)
        N.canonicalPresentation_isConnected (e.symm s))

theorem finite_iff_canonical :
    FinitePolygonGroupPrinciple ↔ CanonicalQuotientGroupPrinciple :=
  ⟨canonical_groups_of_finite_polygons,finite_polygon_groups_of_canonical⟩

theorem actual_surface_group_of_canonical
    (h : CanonicalQuotientGroupPrinciple) :
    OriginalM1TwoObligationsGoal.ClosedSurfaceGroupPrinciple :=
  actual_closed_surface_group_of_finite_polygons (finite_polygon_groups_of_canonical h)

theorem original_M1_of_terminal_and_canonical
    (ht : CapTreeCompletion.TerminalCompletion) (h : CanonicalQuotientGroupPrinciple) :
    OriginalTwoSidedM1 :=
  OriginalM1TwoObligations.original_frozen_goal ht (actual_surface_group_of_canonical h)

theorem original_global_ULC_of_terminal_and_canonical
    (ht : CapTreeCompletion.TerminalCompletion) (h : CanonicalQuotientGroupPrinciple) :
    GlobalComplementULCGoal.OriginalComplementOneULC :=
  GlobalComplementULC.original_complement_of_two_obligations ht
    (actual_surface_group_of_canonical h)


/-- Expected algebraic target for the orientable quotient. Closed positive
 genus consumes the already accepted all-genus surface groups; nonempty
 boundary consumes a free group with the usual rank. No geometric pi1 equality
 is asserted by this definition. -/
def ExpectedOrientable (p n : ℕ) : Type :=
  match n with
  | 0 => match p with
    | 0 => PUnit
    | q+1 => StandardSurfaceModels.Orientable q
  | q+1 => FreeGroup (Fin (2*p+q))

def ExpectedNonorientable (p n : ℕ) : Type :=
  match n with
  | 0 => match p with
    | 0 => PUnit
    | 1 => StandardSurfaceModels.Projective
    | q+2 => StandardSurfaceModels.Nonorientable q
  | q+1 => FreeGroup (Fin (p+q))

instance expectedOrientableGroup (p n : ℕ) : Group (ExpectedOrientable p n) := by
  cases n with
  | zero => cases p <;> dsimp only [ExpectedOrientable] <;> infer_instance
  | succ n => dsimp only [ExpectedOrientable]; infer_instance

instance expectedNonorientableGroup (p n : ℕ) : Group (ExpectedNonorientable p n) := by
  cases n with
  | zero =>
    cases p with
    | zero => dsimp only [ExpectedNonorientable]; infer_instance
    | succ p => cases p <;> dsimp only [ExpectedNonorientable] <;> infer_instance
  | succ n => dsimp only [ExpectedNonorientable]; infer_instance

theorem expected_orientable_noPerfect (p n : ℕ) :
    NoPerfectSubgroups (ExpectedOrientable p n) := by
  cases n with
  | zero =>
    cases p with
    | zero => exact OriginalKernelImageDetection.noPerfectSubgroups_of_solvable PUnit
    | succ p => exact StandardSurfaceModels.orientable_noPerfect p
  | succ n =>
    change NoPerfectSubgroups (FreeGroup (Fin (2*p+n)))
    exact FreeTargetImageDetection.noPerfectSubgroups_of_free _

theorem expected_nonorientable_noPerfect (p n : ℕ) :
    NoPerfectSubgroups (ExpectedNonorientable p n) := by
  cases n with
  | zero =>
    cases p with
    | zero => exact OriginalKernelImageDetection.noPerfectSubgroups_of_solvable PUnit
    | succ p =>
      cases p with
      | zero => exact StandardSurfaceModels.projective_noPerfect
      | succ p => exact StandardSurfaceModels.nonorientable_noPerfect p
  | succ n =>
    change NoPerfectSubgroups (FreeGroup (Fin (p+n)))
    exact FreeTargetImageDetection.noPerfectSubgroups_of_free _

/-- THIS identification remains unproved. Its source is fixed to the literal
 disk quotient and its basepoint to the image of zero; its target is fixed to
 the already verified standard algebra. All genera and boundary counts occur. -/
def CanonicalPi1Identification : Prop :=
  (∀ p n : ℕ, (1 ≤ p ∨ 1 ≤ n) →
    Nonempty (FundamentalGroup (Quot (OrientableRel p n)) (orientableCenter p n)
      ≃* ExpectedOrientable p n)) ∧
  (∀ p n : ℕ, 1 ≤ p →
    Nonempty (FundamentalGroup (Quot (NonOrientableRel p n)) (nonorientableCenter p n)
      ≃* ExpectedNonorientable p n))

theorem canonical_groups_of_pi1_identification
    (h : CanonicalPi1Identification) : CanonicalQuotientGroupPrinciple := by
  constructor
  · intro p n ha
    obtain ⟨e⟩ := h.1 p n ha
    exact FreeKernelPerfectExclusion.noPerfect_of_injective e.toMonoidHom e.injective
      (expected_orientable_noPerfect p n)
  · intro p n ha
    obtain ⟨e⟩ := h.2 p n ha
    exact FreeKernelPerfectExclusion.noPerfect_of_injective e.toMonoidHom e.injective
      (expected_nonorientable_noPerfect p n)

theorem original_M1_of_terminal_and_identification
    (ht : CapTreeCompletion.TerminalCompletion) (h : CanonicalPi1Identification) :
    OriginalTwoSidedM1 :=
  original_M1_of_terminal_and_canonical ht (canonical_groups_of_pi1_identification h)

end RauzyN4.CanonicalSurfaceGroupReduction
end -- original file-level noncomputable section
/- END EXACT PART CanonicalSurfaceGroupReduction -/
