import RauzyN4.OriginalHighHitMarkedOrbit

/-! Reduction to recurrent FIXED marked carriers is a genuine pointed-open
germ equivalence, not only a row-period computation or a homology isomorphism.
No standard plane/half-plane model or local H2 value is asserted. -/
noncomputable section
open Set
namespace RauzyN4.PunctureGeometry.CompleteHitTower.HighHitDynamics
open Coloured.Common Coloured.Common.Cofaces Coloured.Common.Cofaces.Faces
open Coloured.Common.Cofaces.ExactStrata
open Coloured.Common.OriginalLC1
set_option autoImplicit false
set_option Elab.async false
attribute [local irreducible] nextIndex successorMask

/-- The actual marked point and both original open neighborhoods are retained. -/
theorem original_high_hit_recurrent_pointed_germ (r : Fin 12)
    (x : rootContact r) (n : ℕ) (h : 3 ≤ (rootHitSet r n x).card) :
    ∃ i : HighHitIndex, (nextIndex^[4]) i.val = i.val ∧
      ∃ U : Set (rootContact r), ∃ V : Set (K i.val),
        ∃ hx : x ∈ U, ∃ hq : highHitPoint i ∈ V,
          IsOpen U ∧ IsOpen V ∧ ∃ e : V ≃ₜ U,
            e ⟨highHitPoint i,hq⟩ = ⟨x,hx⟩ := by
  have hm : 3 ≤ multiplicity r n x := by rwa [multiplicity_eq_full_hit_card]
  let P : HighPosition r n x := ⟨trace r x n,hm⟩
  let Q := markedOrbit P 4
  let i := Q.position.highHitIndex Q.high
  have hperiod : (nextIndex^[4]) i.val = i.val := by
    change (nextIndex^[4]) Q.position.index = Q.position.index
    have hp := markedOrbit_row_period P 0
    simp only [Nat.zero_add,markedOrbit_index] at hp
    change (nextIndex^[4]) ((nextIndex^[4]) P.position.index) =
      (nextIndex^[4]) P.position.index
    rw [← Function.iterate_add_apply]
    exact hp
  have hq : highHitPoint i ∈ Q.position.modelOpen := by
    rw [← Q.position.normalizedPoint_eq_highHitPoint Q.high]
    exact Q.position.normalizedPoint_in_modelOpen
  refine ⟨i,hperiod,rootGermOpen r (n+4) x,Q.position.modelOpen,
    rootGermOpen_self r (n+4) x,hq,rootGermOpen_isOpen r (n+4) x,
    Q.position.modelOpen_isOpen,Q.position.germChart,?_⟩
  have he : (⟨highHitPoint i,hq⟩ : Q.position.modelOpen) =
      ⟨Q.position.normalizedPoint,Q.position.normalizedPoint_in_modelOpen⟩ :=
    Subtype.ext (Q.position.normalizedPoint_eq_highHitPoint Q.high).symm
  exact (congrArg (fun z : Q.position.modelOpen => Q.position.germChart z) he).trans
    Q.position.germChart_point

end RauzyN4.PunctureGeometry.CompleteHitTower.HighHitDynamics
