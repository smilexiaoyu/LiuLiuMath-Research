import RauzyN4.OriginalControlledCompletionCertified
import RauzyN4.TerminalForestCertified
import RauzyN4.OriginalCollarlessSurfaceFactorization
import RauzyN4.ActualClosedSurfaceGroupCertified

/-!
Actual local inclusion factorizations for the original n4 sides.

The finite capture, its completion, the boundary component, and both based
group arrows are produced internally. The general completion theorem and
the actual closed-surface group computation are already proved inputs from
the accepted chain; no completion or surface-group proposition is assumed.

Source proofs: TerminalToOriginalSurfaceFactorization.lean (collarless M1
checkpoint), OriginalM1TwoObligations.lean (same checkpoint), and
ActualClosedSurfaceGroupCertified.actual_noPerfect_subgroups.
-/
noncomputable section
open Set Topology
open scoped Manifold ContinuousMap
open DifferentialGeometry.Topology

namespace RauzyN4.OriginalCompletionLocalFactorization

open R148ActualSphereCompactification R148ActualEuclideanBoundarySphere
open SameKernelHomotopyGoal EndImageFillingGoal
open CompletionGluing CompletionBoundaryCharts CompletionBoundarySurfaceGoal
open CompletionBoundaryDecompositionGoal CompletionSurfaceFactorGoal
open ActualCompletionBoundaryComponents
open GlobalPairEmbedding GlobalSafeRemainder GlobalLocalCapture

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

/-- The actual finite-cell capture and its boundary surface factor the
literal inclusion of an entire original side germ. -/
theorem original_window_surface_factorization :
    ∀ (central : Z4), IsA3 central → ∀ (inside : Bool) (p : stablePlane),
      p ∈ frontier (planeTranslate central) → ∀ epsilon : ℝ, 0 < epsilon →
        ∃ delta : ℝ, 0 < delta ∧ delta ≤ epsilon ∧
          ∃ (q : ℕ) (A : Finset GCell) (a : stablePlane),
            (∀ d ∈ A, GlobalStops q d) ∧ a ∈ interior (carrier A) ∧
            ∃ hU : pathComponentIn (interior (carrier A)) a ⊆
                side central inside ∩ Metric.ball p epsilon,
              ∃ c : Completion ↥(pathComponentIn (interior (carrier A)) a),
                ∃ bc : BoundaryCharts halfInterior c,
                  ∃ (i : ComponentIndex c) (D : SurfaceNeighborhood c i),
                    ∃ hAU : side central inside ∩ Metric.ball p delta ⊆
                        pathComponentIn (interior (carrier A)) a,
                      ∃ hf : ∀ b : ↥(side central inside ∩ Metric.ball p delta),
                        c.inclusion (Set.inclusion hAU b) ∈ D.domain,
                        ∀ b : ↥(side central inside ∩ Metric.ball p delta),
                          ∃ psi : FundamentalGroup ↥(componentSet c i)
                              (surfaceLift D (EndInclusionFactorization.localInclusion hAU) hf b) →*
                              FundamentalGroup ↥(side central inside ∩ Metric.ball p epsilon)
                                (Set.inclusion (hAU.trans hU) b),
                            psi.comp (FundamentalGroup.map
                              (surfaceLift D (EndInclusionFactorization.localInclusion hAU) hf) b) =
                              FundamentalGroup.map
                                (EndInclusionFactorization.localInclusion (hAU.trans hU)) b := by
  intro central hc inside p hp epsilon hepsilon
  obtain ⟨q,A,a,r,hr,hA,ha,hcatch,hsmall,C,hforest⟩ :=
    TerminalForestCertified.original_both_sides_terminal_forest
      central hc inside p hp epsilon hepsilon
  let U : Set stablePlane := pathComponentIn (interior (carrier A)) a
  have hU : U ⊆ side central inside ∩ Metric.ball p epsilon := hsmall
  have hside : U ⊆ side central inside := hU.trans inter_subset_left
  have hcatch' : side central inside ∩ Metric.ball p (min r epsilon) ⊆ U := by
    intro x hx
    exact hcatch ⟨hx.1,Metric.ball_subset_ball (min_le_left r epsilon) hx.2⟩
  obtain ⟨c,bc⟩ :=
    OriginalControlledCompletionCertified.actual_component_boundaryCompletion q A hA a ha
  obtain ⟨i,hgerm,D,delta,hd,hdr,hAU,hf,hfactor⟩ :=
    OriginalCollarlessSurfaceFactorization.original_frozen_goal
      central hc inside p hp U hside (min r epsilon) (lt_min hr hepsilon) hcatch' c bc
  refine ⟨delta,hd,hdr.trans (min_le_right r epsilon),q,A,a,hA,ha,hU,c,bc,i,D,hAU,hf,?_⟩
  intro b
  obtain ⟨psi,hpsi⟩ := hfactor b
  let upper := FundamentalGroup.map (EndInclusionFactorization.localInclusion hU)
    (Set.inclusion hAU b)
  refine ⟨upper.comp psi,?_⟩
  rw [MonoidHom.comp_assoc,hpsi]
  ext g
  exact OriginalKernelImageDetection.map_comp_apply
    (EndInclusionFactorization.localInclusion hAU)
    (EndInclusionFactorization.localInclusion hU) b g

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

/-- The group computation is applied to the actual produced boundary
component, with its actual atlas and compactness/connectedness instances. -/
theorem actual_component_group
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
  exact ActualClosedSurfaceGroups.actual_noPerfect_subgroups ↥(componentSet c i) s

/-- Both arrows and their original inclusion equation are transported to the
fixed Euclidean chart. No equality of the two ambient metrics is assumed. -/
theorem original_local_factorizations :
    ∀ (inside : Bool) (p : Space3), p ∈ euclideanBoundary →
      ∀ epsilon : ℝ, 0 < epsilon →
        ∃ (V : Set Space3), IsOpen V ∧ p ∈ V ∧
          ∃ hVO : V ⊆ Metric.ball p epsilon, ActualGoodFactorization inside hVO := by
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
    original_window_surface_factorization 0 hzero inside x hx eta heta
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
    actual_component_group c bc i (theta b),FundamentalGroup.map theta b,out,hout⟩

end RauzyN4.OriginalCompletionLocalFactorization
