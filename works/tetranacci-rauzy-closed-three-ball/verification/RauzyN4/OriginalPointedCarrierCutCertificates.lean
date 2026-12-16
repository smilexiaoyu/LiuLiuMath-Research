import RauzyN4.OriginalRootTwoHitArcNecessity

/-! Finite certificates for a genuine punctured separation of a FULL carrier.
Each cross intersection is identified with a certified original singleton
joint. Such rows cannot model an unchanged original root local germ. -/
noncomputable section
open Set CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology
namespace RauzyN4.PunctureGeometry.CompleteHitTower.CarrierCuts
open Coloured.Common Coloured.Common.Cofaces Coloured.Common.Cofaces.Faces
open Coloured.Common.Cofaces.Faces.Finite Coloured.Common.Cofaces.ExactStrata
open Coloured.Common.OriginalLC1
set_option autoImplicit false
set_option maxHeartbeats 8000000

structure Plan where
  row : KnownRow
  left : Cells
  right : Cells
  cross : List (KnownRow × Z4)

def Plan.Checks (D : Plan) : Prop :=
  sameCells (D.left ++ D.right) D.row.value.members ∧
  D.left ≠ [] ∧ D.right ≠ [] ∧
  ∀ c ∈ D.left, ∀ d ∈ D.right, ∃ w ∈ D.cross,
    w.1.value.common ∈ Data.singletonIds ∧
      sameCells [c,d] (shiftCells w.2 w.1.value.members)
instance (D : Plan) : Decidable D.Checks := by unfold Plan.Checks; infer_instance

variable (D : Plan) (hd : D.Checks)
include hd

theorem Plan.left_mem {c : Cell} (hc : c ∈ D.left) : c ∈ D.row.value.members :=
  (same_mem hd.1 c).mp (List.mem_append_left _ hc)
theorem Plan.right_mem {c : Cell} (hc : c ∈ D.right) : c ∈ D.row.value.members :=
  (same_mem hd.1 c).mp (List.mem_append_right _ hc)

theorem Plan.cross_meets_only_at (q : R4) (hq : q ∈ joint D.row.value.members)
    (y : R4) (hy : y ∈ carrier D.left ∩ carrier D.right) : y = q := by
  obtain ⟨c,hc,hyc⟩ := mem_iUnion₂.mp hy.1
  obtain ⟨d,hdr,hyd⟩ := mem_iUnion₂.mp hy.2
  obtain ⟨w,_,hw,he⟩ := hd.2.2.2 c hc d hdr
  have hj := row_joint_singleton [c,d] w.1 w.2 he hw
  have hyj : y ∈ joint [c,d] := by
    refine ⟨placed_plane c hyc,?_⟩
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    · exact hyc
    · exact hyd
  have hqj : q ∈ joint [c,d] := by
    refine ⟨hq.1,?_⟩
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with he | he
    · rw [he]; exact hq.2 c (D.left_mem hd hc)
    · rw [he]; exact hq.2 d (D.right_mem hd hdr)
  rw [hj] at hyj hqj
  exact (mem_singleton_iff.mp hyj).trans (mem_singleton_iff.mp hqj).symm

theorem Plan.local_H1_not_zero (q : carrier D.row.value.members)
    (hq : q.val ∈ joint D.row.value.members) :
    ¬ IsZero (integralLocalHomology 1 q) := by
  intro hz
  letI : Subsingleton (integralLocalHomology 1 q) := ModuleCat.subsingleton_of_isZero hz
  let A : Set (carrier D.row.value.members) := Subtype.val ⁻¹' carrier D.left
  let B : Set (carrier D.row.value.members) := Subtype.val ⁻¹' carrier D.right
  have hA : IsClosed A := (carrier_compact D.left).isClosed.preimage continuous_subtype_val
  have hB : IsClosed B := (carrier_compact D.right).isClosed.preimage continuous_subtype_val
  have hcover : A ∪ B = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨e,he,hy⟩ := mem_iUnion₂.mp y.property
    have he' := (same_mem hd.1 e).mpr he
    rcases List.mem_append.mp he' with hleft | hright
    · exact Or.inl (mem_iUnion₂.mpr ⟨e,hleft,hy⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨e,hright,hy⟩)
  have hAB : A ∩ B ⊆ {q} := by
    intro y hy
    exact mem_singleton_iff.mpr (Subtype.ext (D.cross_meets_only_at hd q.val hq y.val hy))
  obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil D.left hd.2.1
  obtain ⟨d,hdr⟩ := List.exists_mem_of_ne_nil D.right hd.2.2.1
  obtain ⟨a,ha,haq⟩ := placed_exists_away c q.val
  obtain ⟨b,hb,hbq⟩ := placed_exists_away d q.val
  have hak : a ∈ carrier D.row.value.members := mem_iUnion₂.mpr ⟨c,D.left_mem hd hc,ha⟩
  have hbk : b ∈ carrier D.row.value.members := mem_iUnion₂.mpr ⟨d,D.right_mem hd hdr,hb⟩
  let aa : carrier D.row.value.members := ⟨a,hak⟩
  let bb : carrier D.row.value.members := ⟨b,hbk⟩
  have haa : aa ∈ A := mem_iUnion₂.mpr ⟨c,hc,ha⟩
  have hbb : bb ∈ B := mem_iUnion₂.mpr ⟨d,hdr,hb⟩
  have haq' : aa ≠ q := fun he => haq (congrArg Subtype.val he)
  have hbq' : bb ≠ q := fun he => hbq (congrArg Subtype.val he)
  letI : PathConnectedSpace (carrier D.row.value.members) :=
    isPathConnected_iff_pathConnectedSpace.mp D.row.value.original_carrier_pathConnected
  exact LocalH1Separation.no_closed_wedge q A B hA hB hcover hAB aa bb haa hbb haq' hbq'
    ⟨PathConnectedSpace.somePath aa bb⟩

theorem Plan.excludes_original_position {r : Fin 12} {n : ℕ} {x : rootContact r}
    (P : Position r n x) (he : P.index = D.row.id) : False := by
  have hrow : Table.row P.index = D.row.value := he ▸ D.row.binding
  have H : ∀ q : K P.index, q.val ∈ joint (Table.row P.index).members →
      ¬ IsZero (integralLocalHomology 1 q) := by
    change ∀ q : carrier (Table.row P.index).members,
      q.val ∈ joint (Table.row P.index).members → ¬ IsZero (integralLocalHomology 1 q)
    rw [hrow]
    exact D.local_H1_not_zero hd
  exact H P.normalizedPoint (by
    rw [(Table.row P.index).full_joint]
    exact P.normalizedPoint_in_common) P.model_local_H1_zero

end RauzyN4.PunctureGeometry.CompleteHitTower.CarrierCuts
