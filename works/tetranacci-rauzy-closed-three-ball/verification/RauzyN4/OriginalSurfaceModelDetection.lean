import RauzyN4.FrozenOriginalSurfaceModelGoal
import RauzyN4.SurfaceExactKernel

/-! Real original-object consequences, with geometric recognition status
kept explicit. Model-detector vanishing is unconditional; M1 still requires
terminal completion AND recognition of the actual C0 surface pi1. -/
noncomputable section
open Set Topology
open scoped ContinuousMap Manifold
namespace RauzyN4.OriginalSurfaceModelDetection
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal SameKernelCommutatorGoal
open EndImageFillingGoal StandardSurfaceModels OriginalSurfaceModelGoal
open OriginalKernelImageDetection FreeKernelPerfectExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

/-- One radius before every model, genus, source basepoint and representation. -/
theorem original_all_surface_detectors : FrozenOriginalAllSurfaceDetectorsGoal := by
  intro p hp epsilon hepsilon
  obtain ⟨delta,hd,hde,hkill⟩ :=
    OriginalEndImageCertified.uniform_original_ball_detection p hp epsilon hepsilon
  refine ⟨delta,hd,hde,?_⟩
  intro inside a k chi
  exact hkill inside a (GroupOf k) (every_standard_model_noPerfect k) chi

/-- The kernel here is literally the existing ORIGINAL local kernel. -/
theorem original_same_kernel_model_image
    (inside : Bool) (V : Set Space3) (hV : IsOpen V)
    (a : ↥(openSide inside ∩ V)) (k : Kind)
    (chi : FundamentalGroup ↥(openSide inside ∩ V) a →* GroupOf k) :
    chi.comp (localKernel inside V a).subtype = 1 :=
  original_kernel_image_eq_one inside V hV a (every_standard_model_noPerfect k) chi

/-- Only geometric recognition remains in this branch; the algebra about
arbitrary (even infinitely generated) subgroups has been fully paid. -/
theorem closed_surface_group_of_presentations
    (hpres : ClosedSurfacePresentationPrinciple) :
    OriginalM1TwoObligationsGoal.ClosedSurfaceGroupPrinciple := by
  intro S _ _ _ _ _ _ _ s
  obtain ⟨k,⟨e⟩⟩ := hpres S s
  exact noPerfect_of_injective e.toMonoidHom e.injective (every_standard_model_noPerfect k)

/-- A conditional integration theorem, NOT an unconditional M1 certificate. -/
theorem original_uniform_filling_from_presentations :
    FrozenPresentationToOriginalM1Goal := by
  intro ht hpres
  exact OriginalCollarlessM1Certified.uniform_original_boundary_from_two_obligations
    ht (closed_surface_group_of_presentations hpres)

end RauzyN4.OriginalSurfaceModelDetection
