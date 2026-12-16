import RauzyN4.OriginalGridRelators

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
namespace RauzyN4.OriginalFiniteRelatorsGoal
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal
open SameKernelCommutatorGoal ControlledGridGoal KernelGridGoal
open OriginalGridBoundary OriginalGridRelators
set_option autoImplicit false
set_option Elab.async false

/-- Every element of the FIXED original local kernel produces a finite actual
face family at any requested scale. Original loop, nullhomotopy, subdivision,
vertices, edges and anchor paths are all produced, not supplied.
Smallness concerns the unbased face loops. The actual transported relators
need not stay in that small ball; all belong to the SAME fixed kernel. -/
def OriginalFiniteKernelRelatorsGoal : Prop :=
  ∀ (inside : Bool) (O : Set Space3), IsOpen O →
  ∀ (a : ↥(openSide inside ∩ O))
    (g : FundamentalGroup ↥(openSide inside ∩ O) a),
    g ∈ localKernel inside O a → ∀ ε : ℝ, 0 < ε →
    ∃ p : Path a a, (Path.Homotopic.Quotient.mk p :
      FundamentalGroup ↥(openSide inside ∩ O) a) = g ∧
    ∃ H : (p.map (localInclusion inside O).continuous).Homotopy
      (Path.refl (localInclusion inside O a)),
    ∃ n : ℕ, 0 < n ∧ ∃ η : ℝ, 0 < η ∧ ∃ R : Replacement H n η,
      g ∈ Subgroup.normalClosure (Set.range (faceRelator H R)) ∧
      ∀ ij : Fin n × Fin n,
        faceRelator H R ij ∈ localKernel inside O a ∧
        ∀ t : unitInterval,
          dist ((actualGrid H R).face ij.1 ij.2 t : Space3)
            (kernelSquare H (position (ij.1.castSucc,ij.2.castSucc)) : Space3) < ε

end RauzyN4.OriginalFiniteRelatorsGoal
