import RauzyN4.OriginalRootAdmissibleGermModels

/-! A global necessary carrier list and a smaller fixed-marked high-hit list.
All original points and exact guards are retained. The lists are not claimed
to be a complete homeomorphism classification or wholly attainable. -/
noncomputable section
open Set
namespace RauzyN4.PunctureGeometry.CompleteHitTower.CarrierCuts
open Coloured.Common Coloured.Common.Cofaces Coloured.Common.Cofaces.Faces
open Coloured.Common.OriginalLC1 HighHitDynamics
set_option autoImplicit false
set_option Elab.async false
attribute [local irreducible] nextIndex successorMask fourthIndex

def survivingRows : Finset (Fin 1220) := Finset.univ \ cutIndices

theorem surviving_rows_card : survivingRows.card = 607 := by
  rw [survivingRows,Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ,Fintype.card_fin,cut_indices_card]

theorem every_original_trace_survives (r : Fin 12) (n : ℕ) (x : rootContact r) :
    (trace r x n).index ∈ survivingRows :=
  Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,original_trace_not_cut r n x⟩

/-- Shrink the old 456 recurrent marked-row bound to 220 while preserving
both open neighborhoods and the actual distinguished point. -/
theorem original_high_hit_pruned_pointed_germ (r : Fin 12) (x : rootContact r)
    (n : ℕ) (h : 3 ≤ (rootHitSet r n x).card) :
    ∃ i : HighHitIndex, i.val ∈ survivingRecurrentRows ∧
      ∃ U : Set (rootContact r), ∃ V : Set (K i.val),
        ∃ hx : x ∈ U, ∃ hq : highHitPoint i ∈ V,
          IsOpen U ∧ IsOpen V ∧ ∃ e : V ≃ₜ U,
            e ⟨highHitPoint i,hq⟩ = ⟨x,hx⟩ := by
  have hm : 3 ≤ multiplicity r n x := by rwa [multiplicity_eq_full_hit_card]
  let P : HighPosition r n x := ⟨trace r x n,hm⟩
  let Q := markedOrbit P 4
  let i := Q.position.highHitIndex Q.high
  have hq : highHitPoint i ∈ Q.position.modelOpen := by
    rw [← Q.position.normalizedPoint_eq_highHitPoint Q.high]
    exact Q.position.normalizedPoint_in_modelOpen
  refine ⟨i,recurrent_high_position_survives P,rootGermOpen r (n+4) x,Q.position.modelOpen,
    rootGermOpen_self r (n+4) x,hq,rootGermOpen_isOpen r (n+4) x,
    Q.position.modelOpen_isOpen,Q.position.germChart,?_⟩
  have he : (⟨highHitPoint i,hq⟩ : Q.position.modelOpen) =
      ⟨Q.position.normalizedPoint,Q.position.normalizedPoint_in_modelOpen⟩ :=
    Subtype.ext (Q.position.normalizedPoint_eq_highHitPoint Q.high).symm
  exact (congrArg (fun z : Q.position.modelOpen => Q.position.germChart z) he).trans
    Q.position.germChart_point

end RauzyN4.PunctureGeometry.CompleteHitTower.CarrierCuts
