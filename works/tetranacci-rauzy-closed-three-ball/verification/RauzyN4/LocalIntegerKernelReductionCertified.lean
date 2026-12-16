import RauzyN4.UniformLocalIntegerCommutator

/-! Complete original-kernel reduction to the explicit local INTEGER H1
input. This theorem does NOT prove that remaining original homology input. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.LocalIntegerKernelReductionCertified
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal SameKernelCommutatorGoal
open LocalIntegerKernelGoal LocalIntegerHomologyControl UniformLocalIntegerCommutator
open ControlledGridGoal KernelGridGoal OriginalKernelGrid OriginalGridBoundary
open OriginalGridRelators SmallLoopKernelCertified
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- All source spaces, actual integer chains, target components, whole-source
nullhomotopies, grids and basepoint paths are constructed internally. The
ONLY extra mathematical premise is the displayed local H1 vanishing. -/
theorem perfection_of_local_integer_homology : KernelPerfectionFromLocalIntegerH1Goal := by
  intro inside hH1 O hO a
  apply le_antisymm
  · rintro g ⟨k,hk,rfl⟩
    exact k.property
  · intro g hg
    obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective g
    have hz := MonoidHom.mem_ker.mp hg
    rw [← hp] at hz
    have hph : (p.map (localInclusion inside O).continuous).Homotopic
        (Path.refl (localInclusion inside O a)) := Path.Homotopic.Quotient.eq.mp hz
    obtain ⟨H⟩ := hph
    have hlocal : ∀ z : ParameterSquare,
        LocalIntegerH1At (openSide inside ∩ O) (kernelSquare H z : Space3) := by
      intro z
      exact inter_open (hH1 _ (kernelSquare H z).property.1) hO
        (kernelSquare H z).property.2
    obtain ⟨δ,hδ,hcomm⟩ := uniform_small_loop_commutator inside O hO (kernelSquare H) hlocal
    let η := δ / 3
    have hη : 0 < η := by dsimp [η]; positivity
    have hηδ : η + η ≤ δ := by dsimp [η]; linarith
    obtain ⟨n,hn,hcell,⟨R⟩⟩ := ControlledGridReplacement.original_controlled_grid
      inside O hO (kernelSquare H) (kernelSquare_boundary_open H) η hη
    rw [← hp]
    apply OriginalFiniteKernelRelators.original_class_commutator_of_faces H R hn
    intro ij
    let d := actualGrid H R
    let b := d.point ij.1.castSucc ij.2.castSucc
    let q := d.face ij.1 ij.2
    let β : Path a b := (d.anchors ij.1.castSucc ij.2.castSucc).cast
      (left_point H R 0).symm rfl
    have he : faceRelator H R ij =
        fundamentalGroupChangeBasepoint β (Path.Homotopic.Quotient.mk q) :=
      idTransport_word (left_point H R 0) _ _
    rw [he]
    exact hcomm (position (ij.1.castSucc,ij.2.castSucc)) b q
      (fun t => (face_small H R hn hcell ij.1 ij.2 t).trans_le hηδ) a β

theorem original_frozen_goal : KernelPerfectionFromLocalIntegerH1Goal :=
  perfection_of_local_integer_homology

theorem component_filling_retained : ComponentIntegerFillingGoal.ComponentBoundaryGoal :=
  ComponentIntegerFillingCertified.original_component_goal

theorem mapped_component_filling_retained :
    MappedComponentFillingGoal.MappedComponentFillingGoal :=
  ComponentIntegerFillingCertified.original_mapped_goal

theorem original_small_kernel_generation_retained :
    SmallKernelGenerationGoal.AllScaleKernelNormalGenerationGoal :=
  SmallLoopKernelCertified.original_frozen_goal

theorem original_boundary_sphere_retained : Goals.RelativeBoundarySphere :=
  R148BoundarySphereGluing.relative_boundary_sphere

end RauzyN4.LocalIntegerKernelReductionCertified
