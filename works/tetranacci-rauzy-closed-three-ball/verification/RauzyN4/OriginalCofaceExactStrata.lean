import RauzyN4.OriginalRootPunctureFilteredStageColimit
import RauzyN4.CommonPointClassification
import RauzyN4.CofaceRootData
import Mathlib.Order.Interval.Set.Infinite

/-! Exact occurrence strata, not just positive joints. A point belongs to
exactly the selected complete carriers, including all excluded occurrences. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common.Cofaces.ExactStrata
open Faces
set_option autoImplicit false
set_option maxHeartbeats 8000000

def exactStratum (L A : Cells) : Set R4 :=
  {x | x ∈ joint A ∧ ∀ c ∈ L, x ∈ placed c → c ∈ A}

theorem exactStratum_subset_joint (L A : Cells) : exactStratum L A ⊆ joint A :=
  fun _ hx => hx.1

theorem exactStratum_nonempty_of_no_extension (L A : Cells)
    (hA : (joint A).Nonempty)
    (he : ∀ c ∈ L, c ∉ A → joint (c :: A) = ∅) :
    (exactStratum L A).Nonempty := by
  obtain ⟨x,hx⟩ := hA
  refine ⟨x,hx,?_⟩
  intro c hc hxc
  by_contra hca
  have h : x ∈ joint (c :: A) :=
    ⟨hx.1,fun d hd => by rcases List.mem_cons.mp hd with rfl | hd; exact hxc; exact hx.2 d hd⟩
  rw [he c hc hca] at h
  exact h

theorem exactStratum_empty_of_singleton_extension (L A : Cells)
    (p : R4) (hA : joint A = {p}) (c : Cell) (hc : c ∈ L) (hna : c ∉ A)
    (he : (joint (c :: A)).Nonempty) : exactStratum L A = ∅ := by
  obtain ⟨y,hy⟩ := he
  have hyA : y ∈ joint A := ⟨hy.1,fun d hd => hy.2 d (List.mem_cons_of_mem c hd)⟩
  have hyp : y = p := by simpa only [hA,mem_singleton_iff] using hyA
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hxp : x = p := by simpa only [hA,mem_singleton_iff] using hx.1
  apply hna
  exact hx.2 c hc (hxp ▸ hyp ▸ hy.2 c List.mem_cons_self)

theorem exactStratum_nonempty_of_infinite (L A : Cells)
    (hA : (joint A).Infinite)
    (he : ∀ c ∈ L, c ∉ A → (joint (c :: A)).Finite) :
    (exactStratum L A).Nonempty := by
  let F : Set R4 := ⋃ c : {c : Cell // c ∈ L ∧ c ∉ A}, joint (c.val :: A)
  letI : Finite {c : Cell // c ∈ L ∧ c ∉ A} :=
    Finite.of_injective (fun c => (⟨c.val,c.property.1⟩ : {c : Cell // c ∈ L}))
      (fun a b h => Subtype.ext (congrArg (fun v : {c : Cell // c ∈ L} => v.val) h))
  have hF : F.Finite := Set.finite_iUnion (fun c => he c.val c.property.1 c.property.2)
  obtain ⟨x,hx,hxf⟩ := (hA.sdiff hF).nonempty
  refine ⟨x,hx,?_⟩
  intro c hc hxc
  by_contra hca
  apply hxf
  refine mem_iUnion.mpr ⟨⟨c,hc,hca⟩,hx.1,?_⟩
  intro d hd
  rcases List.mem_cons.mp hd with rfl | hd
  · exact hxc
  · exact hx.2 d hd

theorem row_joint_singleton (A : Cells) (g : Faces.KnownRow) (b : Z4)
    (h : sameCells A (Faces.shiftCells b g.value.members))
    (hs : g.value.common ∈ Data.singletonIds) :
    joint A = {proj b + contactPoint g.value.common} := by
  rw [Faces.joint_same h,Faces.joint_shift,g.value.full_joint,contact_singleton hs,image_singleton]
  rfl

theorem row_joint_infinite (A : Cells) (g : Faces.KnownRow) (b : Z4)
    (h : sameCells A (Faces.shiftCells b g.value.members))
    (a : ArcData.ArcId) (ha : g.value.common = ArcData.arcId a) :
    (joint A).Infinite := by
  rw [Faces.joint_same h,Faces.joint_shift,g.value.full_joint,ha]
  letI : Infinite ReversingZipper.Interval :=
    Set.infinite_coe_iff.mpr (Set.Icc_infinite (by norm_num : (0:ℝ) < 1))
  have hj : Infinite (contact (ArcData.arcId a)) :=
    Infinite.of_injective (ArcGeometry.originalArcHomeomorph a)
      (ArcGeometry.originalArcHomeomorph a).injective
  exact (Set.infinite_coe_iff.mp hj).image (fun x hx y hy hxy => add_left_cancel hxy)

end RauzyN4.Coloured.Common.Cofaces.ExactStrata
