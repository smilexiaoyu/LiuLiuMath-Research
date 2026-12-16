import RauzyN4.PathWordOperations

/-! Written path-word conjugation retains its exact carrier-valued whisker. -/
noncomputable section
namespace RauzyN4.PathWords
set_option maxHeartbeats 3000000
variable {V E X : Type*} [DecidableEq V] [TopologicalSpace X]
variable (D : Graph V E X) {base : X} (stem : ∀ v,Path base (D.point v))

include stem in
theorem whisker_loop_word (v z : V) (u w : Word E)
    (hu : checked D v z u=true) (hw : checked D z z w=true) :
    ∃ h : checked D v v (u++w++FreeGroup.invRev u)=true,
      (path D v v (u++w++FreeGroup.invRev u) h).Homotopic
        (((path D v z u hu).trans (path D z z w hw)).trans (path D v z u hu).symm) := by
  have h0 := checked_append D hu hw
  have hi := checked_inverse D hu
  have h1 := checked_append D h0 hi
  refine ⟨h1,?_⟩
  have H1 := append_path_homotopy D stem v z v (u++w) (FreeGroup.invRev u) h0 hi h1
  have H2 := append_path_homotopy D stem v z z u w hu hw h0
  have H3 := inverse_path_homotopy D stem v z u hu hi
  exact H1.trans (H2.hcomp H3)

end RauzyN4.PathWords
