import RauzyN4.OriginalRootPrunedPointedGerms
import RauzyN4.ColouredArcOccurrences

/-! Complete pair intersections of fixed marked carrier pieces, with a
linear or cyclic order. These are real arc/singleton statements, NOT a
claim that the pieces are half-disks or that their union is a surface. -/
noncomputable section
open Set
namespace RauzyN4.PunctureGeometry.CompleteHitTower.SeamOrder
open Coloured.Common Coloured.Common.Cofaces Coloured.Common.Cofaces.Faces
open Coloured.Common.Cofaces.Faces.Finite Coloured.Common.Cofaces.ExactStrata
open Coloured.Common.OriginalLC1
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000

structure PairPlan where
  row : KnownRow
  shift : Z4
  arc : ArcData.ArcId
  endpoint : Fin 2

structure Plan where
  row : KnownRow
  ordered : Cells
  cyclic : Bool
  pairs : List PairPlan

abbrev Index (D : Plan) := Fin D.ordered.length
def Plan.cell (D : Plan) (a : Index D) : Cell := D.ordered[a]
def Plan.adjacent (D : Plan) (a b : Index D) : Prop :=
  a.val + 1 = b.val ∨ b.val + 1 = a.val ∨
    (D.cyclic = true ∧
      ((a.val = 0 ∧ b.val + 1 = D.ordered.length) ∨
       (b.val = 0 ∧ a.val + 1 = D.ordered.length)))
instance (D : Plan) (a b : Index D) : Decidable (D.adjacent a b) := by
  unfold Plan.adjacent; infer_instance

def Plan.PairChecks (D : Plan) (a b : Index D) (w : PairPlan) : Prop :=
  sameCells [D.cell a,D.cell b] (shiftCells w.shift w.row.value.members) ∧
    if D.adjacent a b then
      w.row.value.common = ArcData.arcId w.arc ∧
        (3 : ℤ) • w.shift + ArcData.endpoint w.arc w.endpoint = Data.pointNum D.row.value.common
    else w.row.value.common ∈ Data.singletonIds
instance (D : Plan) (a b : Index D) (w : PairPlan) : Decidable (D.PairChecks a b w) := by
  unfold Plan.PairChecks; infer_instance

def Plan.Checks (D : Plan) : Prop :=
  D.ordered.Nodup ∧ sameCells D.ordered D.row.value.members ∧
    3 ≤ D.ordered.length ∧ D.row.value.common ∈ Data.singletonIds ∧
      ∀ a b : Index D, a ≠ b → ∃ w ∈ D.pairs, D.PairChecks a b w
instance (D : Plan) : Decidable D.Checks := by unfold Plan.Checks; infer_instance

def Plan.marker (D : Plan) : R4 := contactPoint D.row.value.common

variable (D : Plan) (hd : D.Checks)
include hd

theorem Plan.marker_in_joint : D.marker ∈ joint D.row.value.members := by
  rw [D.row.value.full_joint,contact_singleton hd.2.2.2.1]
  exact mem_singleton _

theorem Plan.cell_mem (a : Index D) : D.cell a ∈ D.row.value.members :=
  (same_mem hd.2.1 _).mp (List.getElem_mem a.isLt)

theorem Plan.cell_injective : Function.Injective D.cell := by
  intro a b h
  apply Fin.ext
  exact (List.Nodup.getElem_inj_iff hd.1).mp h

theorem Plan.pair_joint_eq_inter (a b : Index D) :
    joint [D.cell a,D.cell b] = placed (D.cell a) ∩ placed (D.cell b) := by
  ext y
  constructor
  · intro hy
    exact ⟨hy.2 _ (by simp),hy.2 _ (by simp)⟩
  · intro hy
    refine ⟨placed_plane _ hy.1,?_⟩
    intro c hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl
    · exact hy.1
    · exact hy.2

theorem Plan.marker_in_pair (a b : Index D) :
    D.marker ∈ joint [D.cell a,D.cell b] := by
  have hq := D.marker_in_joint hd
  refine ⟨hq.1,?_⟩
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  · exact hq.2 _ (D.cell_mem hd a)
  · exact hq.2 _ (D.cell_mem hd b)

/-- Non-neighbors have exactly the distinguished original point as their
ENTIRE intersection, not just as one known common witness. -/
theorem Plan.nonadjacent_intersection (a b : Index D)
    (hne : a ≠ b) (hn : ¬ D.adjacent a b) :
    placed (D.cell a) ∩ placed (D.cell b) = {D.marker} := by
  obtain ⟨w,_,hw⟩ := hd.2.2.2.2 a b hne
  have hs := hw.2
  rw [if_neg hn] at hs
  have hj := row_joint_singleton [D.cell a,D.cell b] w.row w.shift hw.1 hs
  have hm := D.marker_in_pair hd a b
  rw [hj] at hm
  rw [← D.pair_joint_eq_inter hd a b,hj,mem_singleton_iff.mp hm]

/-- Every neighboring pair is one complete old original arc; its marked
point is one of the actual interval endpoints. -/
theorem Plan.adjacent_marked_arc (a b : Index D)
    (hne : a ≠ b) (ha : D.adjacent a b) :
    ∃ k : Fin 2, ∃ e : ReversingZipper.Interval ≃ₜ
      ↥(placed (D.cell a) ∩ placed (D.cell b)),
        (e (VariableZipper.endParam k) : R4) = D.marker := by
  obtain ⟨w,_,hw⟩ := hd.2.2.2.2 a b hne
  have hs := hw.2
  rw [if_pos ha] at hs
  have he : placed (D.cell a) ∩ placed (D.cell b) =
      vectorTranslate (proj w.shift) '' contact (ArcData.arcId w.arc) := by
    rw [← D.pair_joint_eq_inter hd a b,joint_same hw.1,joint_shift,
      w.row.value.full_joint,hs.1]
  let e : ReversingZipper.Interval ≃ₜ ↥(placed (D.cell a) ∩ placed (D.cell b)) :=
    ((ArcGeometry.originalArcHomeomorph w.arc).trans
      ((vectorTranslate (proj w.shift)).image (contact (ArcData.arcId w.arc)))).trans
        (Homeomorph.setCongr he.symm)
  refine ⟨w.endpoint,e,?_⟩
  change proj w.shift +
    (ArcGeometry.originalArcHomeomorph w.arc (VariableZipper.endParam w.endpoint) : R4) = _
  rw [ArcGeometry.originalArcHomeomorph_endpoints]
  change proj w.shift + Coloured.Kernel.rationalPoint (ArcData.endpoint w.arc w.endpoint) =
    Coloured.Kernel.rationalPoint (Data.pointNum D.row.value.common)
  rw [← Occurrences.rationalPoint_translate,hs.2]

end RauzyN4.PunctureGeometry.CompleteHitTower.SeamOrder
