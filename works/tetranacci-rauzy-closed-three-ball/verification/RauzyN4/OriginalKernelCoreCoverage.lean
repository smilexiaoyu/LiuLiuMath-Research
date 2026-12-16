import RauzyN4.OriginalKernelCoreNeighborhood
import RauzyN4.OriginalKernelCoreConjugation

/-! Full coverage of the same original kernel by actual small PL sources.

For a given original kernel element, its actual closed-side nullhomotopy
provides a compact reference image. One uniform whole-source tolerance is
chosen before the actual subdivision. Each produced face loop is carried
by a connected finite PL core inside that tolerance, so the WHOLE core has
a nullhomotopic inclusion into the unchanged closed side. Actual connector
paths then turn the proved normal generation into ordinary generation.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalKernelCoreCoverage
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal SameKernelCommutatorGoal
open MixedCoreGoal MixedTraceCarriedLoops OriginalKernelCoverageGoal
open OriginalKernelCoreNeighborhood OriginalKernelCoreConjugation
open ControlledGridGoal KernelGridGoal OriginalKernelGrid OriginalGridBoundary OriginalGridRelators

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- A particular original kernel element produces an actual finite grid of
small-core source elements. The radius is chosen from its actual compact
nullhomotopy before selecting the grid or any of the PL neighborhoods. -/
theorem original_class_mem_small_core_normalClosure
    (inside : Bool) (O : Set Space3) (hO : IsOpen O)
    (a : ↥(openSide inside ∩ O))
    (g : FundamentalGroup ↥(openSide inside ∩ O) a)
    (hg : g ∈ localKernel inside O a) (ε : ℝ) (hε : 0 < ε) :
    g ∈ Subgroup.normalClosure (actualSmallCoreLoops inside O a ε) := by
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective g
  have hz := MonoidHom.mem_ker.mp hg
  rw [← hp] at hz
  have hph : (p.map (localInclusion inside O).continuous).Homotopic
      (Path.refl (localInclusion inside O a)) := Path.Homotopic.Quotient.eq.mp hz
  obtain ⟨H⟩ := hph
  let K : Set Space3 := Set.range (fun z => (kernelSquare H z : Space3))
  have hK : IsCompact K :=
    isCompact_range (continuous_subtype_val.comp (kernelSquare H).continuous)
  have hKN : K ⊆ closedSide inside ∩ O := by
    rintro z ⟨t, rfl⟩
    exact (kernelSquare H t).property
  obtain ⟨δ, hδ, hnull⟩ := compact_nullhomotopic_radius inside O hO K hK hKN
  let ρ := min ε δ
  have hρ : 0 < ρ := lt_min hε hδ
  let η := ρ / 3
  have hη : 0 < η := by dsimp [η]; positivity
  have hηρ : η + η ≤ ρ := by dsimp [η]; linarith
  obtain ⟨n, hn, hcell, ⟨R⟩⟩ :=
    ControlledGridReplacement.original_controlled_grid
      inside O hO (kernelSquare H) (kernelSquare_boundary_open H) η hη
  have hA : IsOpen (openSide inside ∩ O) := by
    apply IsOpen.inter _ hO
    cases inside
    · exact euclideanOutside_isOpen
    · exact euclideanInside_isOpen
  have hface : Set.range (faceRelator H R) ⊆ actualSmallCoreLoops inside O a ε := by
    rintro z ⟨ij, rfl⟩
    let d := actualGrid H R
    let c : ↥(closedSide inside ∩ O) :=
      kernelSquare H (position (ij.1.castSucc, ij.2.castSucc))
    let b := d.point ij.1.castSucc ij.2.castSucc
    let q := d.face ij.1 ij.2
    let β : Path a b := (d.anchors ij.1.castSucc ij.2.castSucc).cast
      (left_point H R 0).symm rfl
    have hsmall : ∀ t, dist (q t : Space3) (c : Space3) < ρ := by
      intro t
      exact (face_small H R hn hcell ij.1 ij.2 t).trans_le hηρ
    obtain ⟨C, hC, hCsmall, hqC⟩ :=
      loop_carried_by_small_core (openSide inside ∩ O) hA c.val ρ b q hsmall
    have hcK : (c : Space3) ∈ K :=
      Set.mem_range_self (position (ij.1.castSucc, ij.2.castSucc))
    have hwhole :
        ((localInclusion inside O).comp (ContinuousMap.inclusion C.inside)).Nullhomotopic :=
      hnull c hcK C.carrier (ContinuousMap.inclusion C.inside)
        (fun z => (hCsmall z).trans_le (min_le_right ε δ))
    obtain ⟨x, βC, γ, hγ⟩ := transported_loop_in_core_image C a b q β hqC
    have hrelator : faceRelator H R ij =
        fundamentalGroupChangeBasepoint β (Path.Homotopic.Quotient.mk q) :=
      SmallLoopKernelCertified.idTransport_word (left_point H R 0) _ _
    exact ⟨C, hC, c, (fun z => (hCsmall z).trans_le (min_le_left ε δ)),
      hwhole, x, βC, γ, hγ.trans hrelator.symm⟩
  apply (Subgroup.normalClosure_mono hface)
  rw [← hp]
  exact original_class_mem_face_normalClosure H R hn

/-- Every generator is an actual source whose entire image lies in the
literal original κ, by its produced whole-source closed-side nullhomotopy. -/
theorem actualSmallCoreLoops_subset_kernel
    (inside : Bool) (O : Set Space3) (a : ↥(openSide inside ∩ O)) (ε : ℝ) :
    actualSmallCoreLoops inside O a ε ⊆ localKernel inside O a := by
  rintro g ⟨C, hC, c, hsmall, hn, x, β, γ, hγ⟩
  rw [← hγ]
  exact SameKernelIntegralBoundary.transported_source_mem_kernel
    (ContinuousMap.inclusion C.inside) (localInclusion inside O) hn x a β γ

/-- Full same-κ coverage at every positive geometric scale. This does not
replace the infinite source family by one finite source onto the whole κ. -/
theorem original_all_scale_core_coverage : AllScaleOriginalKernelCoreCoverage := by
  intro inside O hO a ε hε
  apply le_antisymm
  · intro g hg
    rw [← actualSmallCoreLoops_normalClosure_eq_closure]
    exact original_class_mem_small_core_normalClosure inside O hO a g hg ε hε
  · exact (Subgroup.closure_le _).mpr (actualSmallCoreLoops_subset_kernel inside O a ε)

end RauzyN4.OriginalKernelCoreCoverage
