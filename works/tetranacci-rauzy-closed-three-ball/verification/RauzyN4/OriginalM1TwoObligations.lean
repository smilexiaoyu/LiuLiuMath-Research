import RauzyN4.FrozenOriginalM1TwoObligationsGoal

/-! Complete original-coordinate bridge. All actual finite-cell captures,
compact surfaces, retractions, basepoint tracks and factorization arrows
are internally produced. Only terminal compactification and the standard
closed-surface group theorem remain named mathematical inputs. -/
noncomputable section
open Set Topology
open scoped Manifold ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.OriginalM1TwoObligations
open R148ActualSphereCompactification R148ActualEuclideanBoundarySphere
open SameKernelHomotopyGoal EndImageFillingGoal OriginalM1TwoObligationsGoal
open CompletionGluing CompletionBoundaryCharts CompletionBoundarySurfaceGoal
open CompletionBoundaryDecompositionGoal CompletionSurfaceFactorGoal
open ActualCompletionBoundaryComponents
open GlobalPairEmbedding GlobalSafeRemainder GlobalLocalCapture
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

/-- The literal original inside and outside in the fixed Euclidean chart. -/
theorem actual_side_coordinates (inside : Bool) (z : stablePlane) :
    z ∈ side 0 inside ↔ planeEuclideanHomeomorph z ∈ openSide inside := by
  cases inside with
  | false =>
    change z ∈ (planeTranslate 0)ᶜ ↔ z ∈ planeEuclideanHomeomorph ⁻¹' euclideanOutside
    rw [euclideanOutside_preimage]
  | true =>
    change z ∈ interior (planeTranslate 0) ↔ z ∈ planeEuclideanHomeomorph ⁻¹' euclideanInside
    rw [euclideanInside_preimage]

/-- The supplied general theorem is applied to the produced actual atlas,
not to an arbitrary topological factor with a misleading surface name. -/
theorem actual_component_group (hs : ClosedSurfaceGroupPrinciple)
    {X : Type} [TopologicalSpace X] (c : Completion X)
    (bc : BoundaryCharts halfInterior c) (i : ComponentIndex c)
    (s : ↥(componentSet c i)) :
    NoPerfectSubgroups (FundamentalGroup ↥(componentSet c i) s) := by
  letI := componentAtlas c bc i
  have h := component_surface c bc i
  letI := h.1
  letI := h.2.1
  letI := h.2.2.1
  letI := h.2.2.2
  exact hs ↥(componentSet c i) s

/-- Transport BOTH arrows and their original inclusion equation, without
identifying the stable-plane metric with the fixed Euclidean metric. -/
theorem original_local_factorizations
    (ht : CapTreeCompletion.TerminalCompletion)
    (hs : ClosedSurfaceGroupPrinciple) : LocalGoodFactorizations := by
  intro inside p hp epsilon hepsilon
  let e := planeEuclideanHomeomorph
  let x : stablePlane := e.symm p
  have hex : e x = p := e.apply_symm_apply p
  have hx : x ∈ frontier (planeTranslate 0) := by
    rw [← euclideanBoundary_preimage]
    change e x ∈ euclideanBoundary
    rwa [hex]
  have hopen : IsOpen (e ⁻¹' Metric.ball p epsilon) :=
    Metric.isOpen_ball.preimage e.continuous
  have hmem : x ∈ e ⁻¹' Metric.ball p epsilon := by
    change e x ∈ Metric.ball p epsilon
    rw [hex]
    exact Metric.mem_ball_self hepsilon
  obtain ⟨eta,heta,hball⟩ := Metric.isOpen_iff.mp hopen x hmem
  have hzero : IsA3 (0 : Z4) := by norm_num [IsA3]
  obtain ⟨delta,hd,hde,q,A,a,hA,ha,hU,c,bc,i,D,hAU,hcap,hfactor⟩ :=
    TerminalToOriginalSurfaceFactorization.original_frozen_goal
      ht 0 hzero inside x hx eta heta
  let V : Set Space3 := e '' Metric.ball x delta
  have hV : IsOpen V := e.isOpenMap _ Metric.isOpen_ball
  have hpV : p ∈ V := ⟨x,Metric.mem_ball_self hd,hex⟩
  have hVO : V ⊆ Metric.ball p epsilon := by
    rintro y ⟨z,hz,rfl⟩
    exact hball (Metric.ball_subset_ball hde hz)
  refine ⟨V,hV,hpV,hVO,?_⟩
  have hdown (b : ↥(openSide inside ∩ V)) :
      e.symm b.val ∈ side 0 inside ∩ Metric.ball x delta := by
    refine ⟨?_,?_⟩
    · apply (actual_side_coordinates inside _).mpr
      simpa only [e,planeEuclideanHomeomorph.apply_symm_apply] using b.property.1
    · obtain ⟨z,hz,hzv⟩ := b.property.2
      rw [← hzv,e.symm_apply_apply]
      exact hz
  let down : C(↥(openSide inside ∩ V),↥(side 0 inside ∩ Metric.ball x delta)) :=
    ⟨fun b => ⟨e.symm b.val,hdown b⟩,
      (e.symm.continuous.comp continuous_subtype_val).subtype_mk hdown⟩
  have hup (b : ↥(side 0 inside ∩ Metric.ball x eta)) :
      e b.val ∈ openSide inside ∩ Metric.ball p epsilon :=
    ⟨(actual_side_coordinates inside _).mp b.property.1,hball b.property.2⟩
  let up : C(↥(side 0 inside ∩ Metric.ball x eta),
      ↥(openSide inside ∩ Metric.ball p epsilon)) :=
    ⟨fun b => ⟨e b.val,hup b⟩,
      (e.continuous.comp continuous_subtype_val).subtype_mk hup⟩
  let inc := EndInclusionFactorization.localInclusion (hAU.trans hU)
  let curve := surfaceLift D (EndInclusionFactorization.localInclusion hAU) hcap
  have hliteral : up.comp (inc.comp down) = sideInclusion inside hVO := by
    apply ContinuousMap.ext
    intro b
    apply Subtype.ext
    exact e.apply_symm_apply b.val
  intro b
  obtain ⟨psi,hpsi⟩ := hfactor (down b)
  let theta := curve.comp down
  have hfact : ∃ out : FundamentalGroup ↥(componentSet c i) (theta b) →*
      FundamentalGroup ↥(openSide inside ∩ Metric.ball p epsilon)
        ((up.comp (inc.comp down)) b),
      out.comp (FundamentalGroup.map theta b) =
        FundamentalGroup.map (up.comp (inc.comp down)) b := by
    refine ⟨(FundamentalGroup.map up (inc (down b))).comp psi,?_⟩
    ext u
    have he : psi (FundamentalGroup.map theta b u) =
        FundamentalGroup.map (inc.comp down) b u := by
      change psi (FundamentalGroup.map (curve.comp down) b u) = _
      rw [← OriginalKernelImageDetection.map_comp_apply down curve b u]
      have hv := congrArg
        (fun k : FundamentalGroup ↥(side 0 inside ∩ Metric.ball x delta) (down b) →*
          FundamentalGroup ↥(side 0 inside ∩ Metric.ball x eta) (inc (down b)) =>
          k (FundamentalGroup.map down b u)) hpsi
      exact hv.trans (OriginalKernelImageDetection.map_comp_apply down inc b u)
    change FundamentalGroup.map up (inc (down b))
      (psi (FundamentalGroup.map theta b u)) = _
    rw [he]
    exact OriginalKernelImageDetection.map_comp_apply (inc.comp down) up b u
  rw [hliteral] at hfact
  obtain ⟨out,hout⟩ := hfact
  exact ⟨FundamentalGroup ↥(componentSet c i) (theta b),inferInstance,
    actual_component_group hs c bc i (theta b),FundamentalGroup.map theta b,out,hout⟩

/-- Complete exact original M1 output: the two named input obligations are
not conclusions, and no product-collar hypothesis is used anywhere. -/
theorem original_frozen_goal : FrozenOriginalM1TwoObligationsGoal := by
  intro ht hs
  exact OriginalLocalFactorizationCriterion.original_frozen_goal.mp
    (original_local_factorizations ht hs)

end RauzyN4.OriginalM1TwoObligations
