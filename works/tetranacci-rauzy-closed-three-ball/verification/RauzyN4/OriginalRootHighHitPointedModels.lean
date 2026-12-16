import RauzyN4.OriginalRootGermLocalHomologyRenormalization

/-! Genuine finite POINTED model reduction for the high-hit branch only.
When at least three distinct complete cells meet, the old full-joint table
fixes the normalized point itself. No high-hit model is here recognized
as a plane/half-plane, and the one/two-hit branches remain separate. -/
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology
namespace RauzyN4.PunctureGeometry.CompleteHitTower
open Coloured.Common Coloured.Common.Cofaces Coloured.Common.Cofaces.Faces
open Coloured.Common.Cofaces.ExactStrata
open Coloured.Common.Cofaces.ExactStrata.Renormalization
open Coloured.Common.OriginalLC1
set_option autoImplicit false
set_option maxHeartbeats 12000000

abbrev HighHitIndex := {i : Fin 1220 // 3 ≤ (Table.row i).members.toFinset.card}

theorem highHitIndex_finite : Finite HighHitIndex := inferInstance

theorem highHitPoint_mem_carrier (i : HighHitIndex) :
    contactPoint (Table.row i.val).common ∈ K i.val := by
  have hj : contactPoint (Table.row i.val).common ∈ joint (Table.row i.val).members := by
    rw [(Table.row i.val).full_joint,contact_singleton (table_three_members_singleton i.val i.property)]
    exact mem_singleton _
  obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil _ (Table.row i.val).nonempty
  exact mem_iUnion₂.mpr ⟨c,hc,hj.2 c hc⟩

def highHitPoint (i : HighHitIndex) : K i.val :=
  ⟨contactPoint (Table.row i.val).common,highHitPoint_mem_carrier i⟩

theorem multiplicity_eq_full_hit_card (r : Fin 12) (n : ℕ) (x : rootContact r) :
    multiplicity r n x = (rootHitSet r n x).card := by
  unfold multiplicity
  rw [hits_eq_original_hitSet]
  exact Finset.card_image_of_injective _ Subtype.val_injective

variable {r : Fin 12} {n : ℕ} {x : rootContact r}

theorem Position.normalizedPoint_in_common (P : Position r n x) :
    P.normalizedPoint.val ∈ contact (Table.row P.index).common := by
  rw [← (Table.row P.index).full_joint]
  apply joint_shift_point P.shift (Table.row P.index).members
  rw [← joint_same P.binding]
  exact (hits_exact r n x).1

def Position.highHitIndex (P : Position r n x) (h : 3 ≤ multiplicity r n x) : HighHitIndex :=
  ⟨P.index,by
    have he := same_shift_card P.binding
    change (hits r n x).toFinset.card = (Table.row P.index).members.toFinset.card at he
    change 3 ≤ (Table.row P.index).members.toFinset.card
    exact he ▸ h⟩

theorem Position.normalizedPoint_eq_highHitPoint (P : Position r n x)
    (h : 3 ≤ multiplicity r n x) :
    P.normalizedPoint = highHitPoint (P.highHitIndex h) := by
  apply Subtype.ext
  change P.normalizedPoint.val = contactPoint (Table.row P.index).common
  have hj := P.normalizedPoint_in_common
  rw [contact_singleton (table_three_members_singleton P.index (P.highHitIndex h).property)] at hj
  exact mem_singleton_iff.mp hj

def Position.highHitLocalHomologyIso (P : Position r n x)
    (h : 3 ≤ multiplicity r n x) (d : ℕ) :
    OriginalIntegralHomology.rootLocalHomology r x d ≅
      integralLocalHomology d (highHitPoint (P.highHitIndex h)) := by
  have e := P.originalLocalHomologyIso d
  rw [P.normalizedPoint_eq_highHitPoint h] at e
  exact e

/-- The condition is on the OLD complete original hit set. The finite marked
model is then constructed, not passed as an unproved classification premise. -/
theorem original_high_hit_local_model (r : Fin 12) (x : rootContact r) (n : ℕ)
    (h : 3 ≤ (rootHitSet r n x).card) :
    ∃ i : HighHitIndex, ∀ d : ℕ,
      Nonempty (OriginalIntegralHomology.rootLocalHomology r x d ≅
        integralLocalHomology d (highHitPoint i)) := by
  have hm : 3 ≤ multiplicity r n x := by rwa [multiplicity_eq_full_hit_card]
  let P := trace r x n
  exact ⟨P.highHitIndex hm,fun d => ⟨P.highHitLocalHomologyIso hm d⟩⟩

theorem original_high_hit_pointed_germ (r : Fin 12) (x : rootContact r) (n : ℕ)
    (h : 3 ≤ (rootHitSet r n x).card) :
    ∃ i : HighHitIndex, ∃ U : Set (rootContact r), ∃ V : Set (K i.val),
      ∃ hx : x ∈ U, ∃ hq : highHitPoint i ∈ V,
        IsOpen U ∧ IsOpen V ∧ ∃ e : V ≃ₜ U, e ⟨highHitPoint i,hq⟩ = ⟨x,hx⟩ := by
  have hm : 3 ≤ multiplicity r n x := by rwa [multiplicity_eq_full_hit_card]
  let P := trace r x n
  have hq : highHitPoint (P.highHitIndex hm) ∈ P.modelOpen := by
    rw [← P.normalizedPoint_eq_highHitPoint hm]
    exact P.normalizedPoint_in_modelOpen
  refine ⟨P.highHitIndex hm,rootGermOpen r n x,P.modelOpen,
    rootGermOpen_self r n x,hq,rootGermOpen_isOpen r n x,P.modelOpen_isOpen,P.germChart,?_⟩
  have he : (⟨highHitPoint (P.highHitIndex hm),hq⟩ : P.modelOpen) =
      ⟨P.normalizedPoint,P.normalizedPoint_in_modelOpen⟩ :=
    Subtype.ext (P.normalizedPoint_eq_highHitPoint hm).symm
  exact (congrArg (fun z : P.modelOpen => P.germChart z) he).trans P.germChart_point

end RauzyN4.PunctureGeometry.CompleteHitTower
