import RauzyN4.ActualPathGrid

noncomputable section
open Classical
namespace RauzyN4.GridNormalGoal
open ActualPathGrid
set_option autoImplicit false
set_option Elab.async false

def GridNormalGenerationGoal : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (n m : ℕ) (d : Grid (X := X) n m),
    (Path.Homotopic.Quotient.mk d.outer : FundamentalGroup X (d.point 0 0)) ∈
      Subgroup.normalClosure (Set.range (fun ij : Fin n × Fin m =>
        word (d.anchors ij.1.castSucc ij.2.castSucc) (d.face ij.1 ij.2)
          (d.anchors ij.1.castSucc ij.2.castSucc)))

end RauzyN4.GridNormalGoal
