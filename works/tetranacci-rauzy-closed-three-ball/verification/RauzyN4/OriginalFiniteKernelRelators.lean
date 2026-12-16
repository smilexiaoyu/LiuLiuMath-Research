import RauzyN4.FrozenOriginalFiniteRelatorsGoal
import RauzyN4.CompactImageSmallLoopKernel

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
namespace RauzyN4.OriginalFiniteKernelRelators
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal
open SameKernelCommutatorGoal ControlledGridGoal KernelGridGoal OriginalKernelGrid
open OriginalGridBoundary OriginalGridRelators CompactImageSmallLoopKernel
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- Universal original-kernel producer: every relation is decomposed into a
finite family of arbitrarily small physical face loops, with original anchor
paths, all in the SAME fixed kernel. No small-face filling is assumed. -/
theorem original_finite_kernel_relators :
    OriginalFiniteRelatorsGoal.OriginalFiniteKernelRelatorsGoal := by
  intro inside O hO a g hg ε hε
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective g
  have hz := MonoidHom.mem_ker.mp hg
  rw [← hp] at hz
  have hph : (p.map (localInclusion inside O).continuous).Homotopic
      (Path.refl (localInclusion inside O a)) := Path.Homotopic.Quotient.eq.mp hz
  obtain ⟨H⟩ := hph
  obtain ⟨δ,hδ,hnull⟩ := uniform_small_loop_kernel inside O hO (kernelSquare H)
  let η := min (ε / 3) (δ / 3)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηε : η + η ≤ ε := by
    have hh : η ≤ ε / 3 := min_le_left _ _
    linarith
  have hηδ : η + η ≤ δ := by
    have hh : η ≤ δ / 3 := min_le_right _ _
    linarith
  obtain ⟨n,hn,hcell,⟨R⟩⟩ := ControlledGridReplacement.original_controlled_grid
    inside O hO (kernelSquare H) (kernelSquare_boundary_open H) η hη
  refine ⟨p,hp,H,n,hn,η,hη,R,?_,?_⟩
  · rw [← hp]
    exact original_class_mem_face_normalClosure H R hn
  · intro ij
    have hsmall := face_small H R hn hcell ij.1 ij.2
    have hnul := hnull (position (ij.1.castSucc,ij.2.castSucc))
      ((actualGrid H R).point ij.1.castSucc ij.2.castSucc)
      ((actualGrid H R).face ij.1 ij.2) (fun t => (hsmall t).trans_le hηδ)
    exact ⟨faceRelator_mem_kernel H R ij hnul, fun t => (hsmall t).trans_le hηε⟩

theorem original_frozen_goal : OriginalFiniteRelatorsGoal.OriginalFiniteKernelRelatorsGoal :=
  original_finite_kernel_relators

/-- Exact assembly criterion for the NEXT integer filling stage. It does NOT
assert the face commutator memberships without actual geometric input. -/
theorem original_class_commutator_of_faces
    {inside : Bool} {O : Set Space3} {a : ↥(openSide inside ∩ O)} {p : Path a a}
    (H : (p.map (localInclusion inside O).continuous).Homotopy
      (Path.refl (localInclusion inside O a))) {n : ℕ} {η : ℝ}
    (R : Replacement H n η) (hn : 0 < n)
    (hf : ∀ ij, faceRelator H R ij ∈
      (commutator (localKernel inside O a)).map (localKernel inside O a).subtype) :
    (Path.Homotopic.Quotient.mk p : FundamentalGroup ↥(openSide inside ∩ O) a) ∈
      (commutator (localKernel inside O a)).map (localKernel inside O a).subtype := by
  letI : (localKernel inside O a).Normal := by unfold localKernel; infer_instance
  let N := (commutator (localKernel inside O a)).map (localKernel inside O a).subtype
  letI : N.Normal := by dsimp [N]; infer_instance
  let T := idTransport (left_point H R 0)
  have h := ActualGridNormalGeneration.outer_mem_normal (actualGrid H R) (N.comap T)
    (fun i j => hf (i,j))
  change T (Path.Homotopic.Quotient.mk (actualGrid H R).outer) ∈ N at h
  rw [show T (Path.Homotopic.Quotient.mk (actualGrid H R).outer) =
      Path.Homotopic.Quotient.mk p from
        (idTransport_loop _ _).trans (outer_original_class H R hn)] at h
  exact h

end RauzyN4.OriginalFiniteKernelRelators
