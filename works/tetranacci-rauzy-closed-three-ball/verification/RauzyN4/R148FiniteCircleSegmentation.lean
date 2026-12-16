import RauzyN4.R148FiniteCrosscutInsertion
import RauzyN4.R148MarkedCircleArcs
import Mathlib.Topology.Subpath
import Mathlib.Data.Set.Finite.Basic

/-!
Finite decomposition of an actual embedded circle at its actual old-seam
intersection.  Two marked points give two original arcs.  Each further
point is removed from every open arc by a literal subpath split; this proves
finite segmentation instead of assuming a cyclic parameter certificate.

Only the pieces whose whole open image is inside the closed parent are
inserted.  The other pieces lie in the parent outside and are skipped.
This module handles at least two old-seam points.  The separate zero/one
classification is not a parameter-segmentation hypothesis or a theorem here.

This is staging source.  Native elaboration belongs to the root agent.
-/
noncomputable section
open Set Topology
open DifferentialGeometry.Topology
namespace RauzyN4.R148FiniteCircleSegmentation
open R148FiniteJordanProtection R148CellBridges R148JordanRefinementTree
open R148FiniteCrosscutInsertion R148MarkedCircleArcs
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option maxRecDepth 4000

namespace SeamArc

theorem source_not_interior (A : SeamArc) : A.a ∉ A.interior := by
  rintro ⟨t,ht,he⟩
  have ht0 : t = 0 := A.embedded.injective (he.trans A.path.source.symm)
  exact (ne_of_gt ht.1) ht0

theorem target_not_interior (A : SeamArc) : A.b ∉ A.interior := by
  rintro ⟨t,ht,he⟩
  have ht1 : t = 1 := A.embedded.injective (he.trans A.path.target.symm)
  exact (ne_of_lt ht.2) ht1

theorem range_point_cases (A : SeamArc) {x : BoundarySpace}
    (hx : x ∈ range A.path) : x ∈ A.interior ∨ x = A.a ∨ x = A.b := by
  obtain ⟨t,rfl⟩ := hx
  by_cases h0 : t = 0
  · exact Or.inr (Or.inl (h0 ▸ A.path.source))
  by_cases h1 : t = 1
  · exact Or.inr (Or.inr (h1 ▸ A.path.target))
  exact Or.inl (A.mem_interior_of_nonendpoint t h0 h1)

private theorem subpath_injective (A : SeamArc) (s t : unitInterval)
    (hst : s < t) : Function.Injective (A.path.subpath s t) := by
  intro u v huv
  have he : Icc.convexComb s t u = Icc.convexComb s t v :=
    A.embedded.injective huv
  have he' := congrArg (fun r : unitInterval => (r : ℝ)) he
  simp only [Icc.coe_convexComb] at he'
  apply Subtype.ext
  have hst' : (s : ℝ) < (t : ℝ) := hst
  have hm : ((t : ℝ) - s) * (u : ℝ) = ((t : ℝ) - s) * (v : ℝ) := by
    nlinarith [he']
  exact mul_left_cancel₀ (ne_of_gt (sub_pos.mpr hst')) hm

/-- A genuine embedded subpath on a nondegenerate whole parameter interval. -/
def subArc (A : SeamArc) (s t : unitInterval) (hst : s < t) : SeamArc where
  a := A.path s
  b := A.path t
  distinct := fun he => (ne_of_lt hst) (A.embedded.injective he)
  path := A.path.subpath s t
  embedded := IsClosedEmbedding.of_continuous_injective_isClosedMap
    (A.path.subpath s t).continuous (subpath_injective A s t hst)
    (A.path.subpath s t).continuous.isClosedMap

theorem subArc_range (A : SeamArc) (s t : unitInterval) (hst : s < t) :
    range (subArc A s t hst).path = A.path '' Icc s t :=
  Path.range_subpath_of_le A.path s t hst.le

theorem subArc_interior_subset_interval (A : SeamArc) (s t : unitInterval)
    (hst : s < t) : (subArc A s t hst).interior ⊆ A.path '' Ioo s t := by
  rintro x ⟨u,hu,rfl⟩
  refine ⟨Icc.convexComb s t u,⟨?_,?_⟩,rfl⟩
  · have hs : (s : ℝ) < (t : ℝ) := hst
    have hu0 : 0 < (u : ℝ) := hu.1
    have hp := mul_pos hu0 (sub_pos.mpr hs)
    change (s : ℝ) < (1 - (u : ℝ)) * (s : ℝ) + (u : ℝ) * (t : ℝ)
    nlinarith [hp]
  · have hs : (s : ℝ) < (t : ℝ) := hst
    have hu1 : (u : ℝ) < 1 := hu.2
    have hp := mul_pos (sub_pos.mpr hu1) (sub_pos.mpr hs)
    change (1 - (u : ℝ)) * (s : ℝ) + (u : ℝ) * (t : ℝ) < (t : ℝ)
    nlinarith [hp]

theorem subArc_range_subset (A : SeamArc) (s t : unitInterval) (hst : s < t) :
    range (subArc A s t hst).path ⊆ range A.path := by
  rw [subArc_range A s t hst]
  rintro x ⟨u,_,rfl⟩
  exact mem_range_self u

theorem subArc_interior_subset (A : SeamArc) (s t : unitInterval) (hst : s < t) :
    (subArc A s t hst).interior ⊆ A.interior := by
  rintro x hx
  obtain ⟨u,hu,rfl⟩ := subArc_interior_subset_interval A s t hst hx
  exact ⟨u,⟨lt_of_le_of_lt bot_le hu.1,lt_of_lt_of_le hu.2 le_top⟩,rfl⟩

end SeamArc

@[simp] theorem arcCarrier_append (l m : List SeamArc) :
    arcCarrier (l ++ m) = arcCarrier l ∪ arcCarrier m := by
  induction l with
  | nil => simp [arcCarrier]
  | cons A rest ih => simp only [List.cons_append,arcCarrier,ih,union_assoc]

theorem mem_arcCarrier_iff (l : List SeamArc) (x : BoundarySpace) :
    x ∈ arcCarrier l ↔ ∃ A ∈ l, x ∈ range A.path := by
  induction l with
  | nil => simp [arcCarrier]
  | cons A rest ih =>
    simp only [arcCarrier,mem_union,List.mem_cons,ih]
    constructor
    · rintro (hx | ⟨B,hB,hx⟩)
      · exact ⟨A,Or.inl rfl,hx⟩
      · exact ⟨B,Or.inr hB,hx⟩
    · rintro ⟨B,(rfl | hB),hx⟩
      · exact Or.inl hx
      · exact Or.inr ⟨B,hB,hx⟩

theorem compatible_subpieces {A B C D : SeamArc} (hAB : R148FiniteCrosscutInsertion.Compatible A B)
    (hC : range C.path ⊆ range A.path ∧ C.interior ⊆ A.interior)
    (hD : range D.path ⊆ range B.path ∧ D.interior ⊆ B.interior) :
    R148FiniteCrosscutInsertion.Compatible C D := by
  constructor
  · exact disjoint_left.mpr (fun x hx hy =>
      disjoint_left.mp hAB.1 (hC.2 hx) (hD.1 hy))
  · exact disjoint_left.mpr (fun x hx hy =>
      disjoint_left.mp hAB.2 (hD.2 hx) (hC.1 hy))

/-- Cutting at one actual point preserves complete carriers and compatibility.
Points already outside the open image do not introduce a degenerate path. -/
theorem split_arc_at_point (A : SeamArc) (x : BoundarySpace) :
    ∃ l : List SeamArc, l.Pairwise R148FiniteCrosscutInsertion.Compatible ∧ arcCarrier l = range A.path ∧
      ∀ B ∈ l, range B.path ⊆ range A.path ∧ B.interior ⊆ A.interior ∧
        B.a ∈ ({A.a,A.b} ∪ {x} : Set BoundarySpace) ∧
        B.b ∈ ({A.a,A.b} ∪ {x} : Set BoundarySpace) ∧ x ∉ B.interior := by
  classical
  by_cases hx : x ∈ A.interior
  · obtain ⟨t,ht,htx⟩ := hx
    let L := SeamArc.subArc A 0 t ht.1
    let R := SeamArc.subArc A t 1 ht.2
    have hL : range L.path = A.path '' Icc 0 t := SeamArc.subArc_range A 0 t ht.1
    have hR : range R.path = A.path '' Icc t 1 := SeamArc.subArc_range A t 1 ht.2
    have hLI : L.interior ⊆ A.path '' Ioo 0 t :=
      SeamArc.subArc_interior_subset_interval A 0 t ht.1
    have hRI : R.interior ⊆ A.path '' Ioo t 1 :=
      SeamArc.subArc_interior_subset_interval A t 1 ht.2
    have hcompat : R148FiniteCrosscutInsertion.Compatible L R := by
      constructor
      · apply disjoint_left.mpr
        intro y hy hy'
        obtain ⟨u,hu,huy⟩ := hLI hy
        obtain ⟨v,hv,hvy⟩ := hR ▸ hy'
        have he : u = v := A.embedded.injective (huy.trans hvy.symm)
        exact not_lt_of_ge hv.1 (he ▸ hu.2)
      · apply disjoint_left.mpr
        intro y hy hy'
        obtain ⟨u,hu,huy⟩ := hRI hy
        obtain ⟨v,hv,hvy⟩ := hL ▸ hy'
        have he : u = v := A.embedded.injective (huy.trans hvy.symm)
        exact not_lt_of_ge hv.2 (he ▸ hu.1)
    have hxL : x ∉ L.interior := by
      intro hx'
      obtain ⟨u,hu,hux⟩ := hLI hx'
      have he : u = t := A.embedded.injective (hux.trans htx.symm)
      exact (ne_of_lt hu.2) he
    have hxR : x ∉ R.interior := by
      intro hx'
      obtain ⟨u,hu,hux⟩ := hRI hx'
      have he : u = t := A.embedded.injective (hux.trans htx.symm)
      exact (ne_of_gt hu.1) he
    refine ⟨[L,R],List.pairwise_pair.mpr hcompat,?_,?_⟩
    · simp only [arcCarrier,union_empty,hL,hR]
      ext y
      constructor
      · rintro (⟨u,_,rfl⟩ | ⟨u,_,rfl⟩) <;> exact mem_range_self u
      · rintro ⟨u,rfl⟩
        rcases le_total u t with hu | hu
        · exact Or.inl ⟨u,⟨bot_le,hu⟩,rfl⟩
        · exact Or.inr ⟨u,⟨hu,le_top⟩,rfl⟩
    · intro B hB
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hB
      rcases hB with rfl | rfl
      · refine ⟨SeamArc.subArc_range_subset A 0 t ht.1,
          SeamArc.subArc_interior_subset A 0 t ht.1,?_,?_,hxL⟩
        · change A.path 0 ∈ ({A.a,A.b} ∪ {x} : Set BoundarySpace)
          rw [A.path.source]
          exact Or.inl (Or.inl rfl)
        · change A.path t ∈ ({A.a,A.b} ∪ {x} : Set BoundarySpace)
          exact Or.inr htx
      · refine ⟨SeamArc.subArc_range_subset A t 1 ht.2,
          SeamArc.subArc_interior_subset A t 1 ht.2,?_,?_,hxR⟩
        · change A.path t ∈ ({A.a,A.b} ∪ {x} : Set BoundarySpace)
          exact Or.inr htx
        · change A.path 1 ∈ ({A.a,A.b} ∪ {x} : Set BoundarySpace)
          rw [A.path.target]
          exact Or.inl (Or.inr rfl)
  · refine ⟨[A],by simp,by simp [arcCarrier],?_⟩
    intro B hB
    have he : B = A := List.mem_singleton.mp hB
    subst B
    exact ⟨Subset.rfl,Subset.rfl,Or.inl (Or.inl rfl),
      Or.inl (Or.inr rfl),hx⟩

private theorem arcCarrier_flatMap_eq (l : List SeamArc)
    (f : SeamArc → List SeamArc)
    (hf : ∀ A ∈ l, arcCarrier (f A) = range A.path) :
    arcCarrier (l.flatMap f) = arcCarrier l := by
  induction l with
  | nil => simp [arcCarrier]
  | cons A rest ih =>
    rw [List.flatMap_cons,arcCarrier_append,hf A List.mem_cons_self,
      ih (fun B hB => hf B (List.mem_cons_of_mem A hB))]
    rfl

private theorem compatible_flatMap (l : List SeamArc)
    (f : SeamArc → List SeamArc) (hl : l.Pairwise R148FiniteCrosscutInsertion.Compatible)
    (hpair : ∀ A ∈ l, (f A).Pairwise R148FiniteCrosscutInsertion.Compatible)
    (hsub : ∀ A ∈ l, ∀ B ∈ f A,
      range B.path ⊆ range A.path ∧ B.interior ⊆ A.interior) :
    (l.flatMap f).Pairwise R148FiniteCrosscutInsertion.Compatible := by
  induction l with
  | nil => simp
  | cons A rest ih =>
    have hp := List.pairwise_cons.mp hl
    rw [List.flatMap_cons]
    apply List.pairwise_append.mpr
    refine ⟨hpair A List.mem_cons_self,
      ih hp.2 (fun B hB => hpair B (List.mem_cons_of_mem A hB))
        (fun B hB => hsub B (List.mem_cons_of_mem A hB)),?_⟩
    intro B hB C hC
    obtain ⟨D,hD,hCD⟩ := List.mem_flatMap.mp hC
    exact compatible_subpieces (hp.1 D hD)
      (hsub A List.mem_cons_self B hB)
      (hsub D (List.mem_cons_of_mem A hD) C hCD)

/-- A finite set of actual values yields a finite partition into complete
embedded paths whose whole open images avoid that entire set. -/
theorem partition_arc_avoiding_finset (A : SeamArc) (F : Finset BoundarySpace) :
    ∃ l : List SeamArc, l.Pairwise R148FiniteCrosscutInsertion.Compatible ∧ arcCarrier l = range A.path ∧
      ∀ B ∈ l, range B.path ⊆ range A.path ∧ B.interior ⊆ A.interior ∧
        B.a ∈ ({A.a,A.b} ∪ (F : Set BoundarySpace)) ∧
        B.b ∈ ({A.a,A.b} ∪ (F : Set BoundarySpace)) ∧
        Disjoint B.interior (F : Set BoundarySpace) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨[A],by simp,by simp [arcCarrier],?_⟩
    intro B hB
    have he : B = A := List.mem_singleton.mp hB
    subst B
    refine ⟨Subset.rfl,Subset.rfl,?_,?_,?_⟩ <;> simp
  | @insert x F hx ih =>
    obtain ⟨l,hl,hcarrier,hparts⟩ := ih
    choose f hpair hcover hsub using (fun B : SeamArc => split_arc_at_point B x)
    refine ⟨l.flatMap f,compatible_flatMap l f hl
      (fun B _ => hpair B)
      (fun B _ C hC => ⟨(hsub B C hC).1,(hsub B C hC).2.1⟩),?_,?_⟩
    · exact (arcCarrier_flatMap_eq l f (fun B _ => hcover B)).trans hcarrier
    · intro B hB
      obtain ⟨C,hC,hBC⟩ := List.mem_flatMap.mp hB
      have ho := hparts C hC
      have hn := hsub C B hBC
      have hF : (F : Set BoundarySpace) ⊆ (↑(insert x F) : Set BoundarySpace) := by
        intro y hy
        exact Finset.mem_insert_of_mem hy
      have hold : ({A.a,A.b} ∪ (F : Set BoundarySpace)) ⊆
          ({A.a,A.b} ∪ (↑(insert x F) : Set BoundarySpace)) :=
        union_subset subset_union_left (hF.trans subset_union_right)
      have hend : ({C.a,C.b} ∪ {x} : Set BoundarySpace) ⊆
          ({A.a,A.b} ∪ (↑(insert x F) : Set BoundarySpace)) := by
        intro y hy
        rcases hy with (rfl | rfl) | rfl
        · exact hold ho.2.2.1
        · exact hold ho.2.2.2.1
        · exact Or.inr (Finset.mem_insert_self _ F)
      refine ⟨hn.1.trans ho.1,hn.2.1.trans ho.2.1,
        hend hn.2.2.1,hend hn.2.2.2.1,disjoint_left.mpr ?_⟩
      intro y hy hyF
      rcases Finset.mem_insert.mp hyF with rfl | hyF
      · exact hn.2.2.2.2 hy
      · exact disjoint_left.mp ho.2.2.2.2 (hn.2.1 hy) hyF

/-- Two actual marked points turn a finite set of circle points into a
finite compatible family covering the WHOLE original circle.  Every open
arc avoids the entire finite set, and all endpoints belong to that set. -/
theorem exists_circle_arcs_avoiding_finite_set
    (j : C(loopCircle,BoundarySpace)) (hj : IsClosedEmbedding j)
    (S : Set BoundarySpace) (hS : S.Finite)
    (a b : BoundarySpace) (ha : a ∈ range j) (hb : b ∈ range j)
    (haS : a ∈ S) (hbS : b ∈ S) (hab : a ≠ b) :
    ∃ l : List SeamArc, l.Pairwise R148FiniteCrosscutInsertion.Compatible ∧ arcCarrier l = range j ∧
      ∀ A ∈ l, range A.path ⊆ range j ∧ A.a ∈ S ∧ A.b ∈ S ∧
        Disjoint A.interior S := by
  classical
  obtain ⟨α,β,hα,hβ,hwhole,hmeet⟩ :=
    exists_marked_arcs j hj a b ha hb hab
  let A : SeamArc := ⟨a,b,hab,α,hα⟩
  let B : SeamArc := ⟨b,a,hab.symm,β,hβ⟩
  have hAB : R148FiniteCrosscutInsertion.Compatible A B := by
    constructor
    · apply disjoint_left.mpr
      intro x hx hy
      have hboth : x ∈ range α ∩ range β := ⟨A.interior_subset_range hx,hy⟩
      have hend : x ∈ ({a,b} : Set BoundarySpace) := hmeet ▸ hboth
      rcases hend with rfl | rfl
      · exact SeamArc.source_not_interior A hx
      · exact SeamArc.target_not_interior A hx
    · apply disjoint_left.mpr
      intro x hx hy
      have hboth : x ∈ range α ∩ range β := ⟨hy,B.interior_subset_range hx⟩
      have hend : x ∈ ({a,b} : Set BoundarySpace) := hmeet ▸ hboth
      rcases hend with rfl | rfl
      · exact SeamArc.target_not_interior B hx
      · exact SeamArc.source_not_interior B hx
  let F := hS.toFinset
  have hF : (F : Set BoundarySpace) = S := hS.coe_toFinset
  obtain ⟨lA,hlA,hcA,hpartsA⟩ := partition_arc_avoiding_finset A F
  obtain ⟨lB,hlB,hcB,hpartsB⟩ := partition_arc_avoiding_finset B F
  have hrA : range A.path ⊆ range j := by
    exact (subset_union_left : range α ⊆ range α ∪ range β).trans hwhole.subset
  have hrB : range B.path ⊆ range j := by
    exact (subset_union_right : range β ⊆ range α ∪ range β).trans hwhole.subset
  have heA : ({A.a,A.b} ∪ (F : Set BoundarySpace)) ⊆ S := by
    rintro x ((rfl | rfl) | hx)
    · exact haS
    · exact hbS
    · exact hF ▸ hx
  have heB : ({B.a,B.b} ∪ (F : Set BoundarySpace)) ⊆ S := by
    rintro x ((rfl | rfl) | hx)
    · exact hbS
    · exact haS
    · exact hF ▸ hx
  refine ⟨lA ++ lB,List.pairwise_append.mpr ⟨hlA,hlB,?_⟩,?_,?_⟩
  · intro C hC D hD
    have hC' := hpartsA C hC
    have hD' := hpartsB D hD
    exact compatible_subpieces hAB ⟨hC'.1,hC'.2.1⟩ ⟨hD'.1,hD'.2.1⟩
  · rw [arcCarrier_append,hcA,hcB]
    exact hwhole
  · intro C hC
    rcases List.mem_append.mp hC with hC | hC
    · have hp := hpartsA C hC
      refine ⟨hp.1.trans hrA,heA hp.2.2.1,heA hp.2.2.2.1,?_⟩
      simpa only [hF] using hp.2.2.2.2
    · have hp := hpartsB C hC
      refine ⟨hp.1.trans hrB,heB hp.2.2.1,heB hp.2.2.2.1,?_⟩
      simpa only [hF] using hp.2.2.2.2

/-- An entire open arc avoiding the parent circle lies in one actual side.
This statement retains all open parameter values, not just one sample. -/
theorem arc_interior_parent_side {P : Cell} (T : Refinement P) (A : SeamArc)
    (havoid : Disjoint A.interior T.seams) :
    A.interior ⊆ P.inside ∨ A.interior ⊆ P.outside := by
  have hsafe : A.interior ⊆ (range P.circle)ᶜ := by
    intro x hx hc
    exact disjoint_left.mp havoid hx (T.circle_subset_seams hc)
  exact A.interior_preconnected.subset_or_subset
    P.inside_open P.outside_open P.sides_disjoint
    (hsafe.trans P.sides_cover.symm.subset)

/-- The finite-intersection hypothesis itself constructs BI's full finite
insertion certificate when there are at least two actual seam points.
Outside-parent pieces are discarded only after whole-open-arc side control.
The complete portion of the original circle in the closed parent is covered. -/
theorem exists_parent_seam_arcs_of_two_hits {P : Cell} (T : Refinement P)
    (J : Cell) (hfinite : (range J.circle ∩ T.seams).Finite)
    (htwo : ∃ a ∈ range J.circle ∩ T.seams,
      ∃ b ∈ range J.circle ∩ T.seams, a ≠ b) :
    ∃ arcs : List SeamArc,
      (∀ A ∈ arcs, range A.path ⊆ P.closed ∧ A.a ∈ T.seams ∧
        A.b ∈ T.seams ∧ Disjoint A.interior T.seams) ∧
      arcs.Pairwise R148FiniteCrosscutInsertion.Compatible ∧
      range J.circle ∩ P.closed ⊆ T.seams ∪ arcCarrier arcs ∧
      (∀ A ∈ arcs, range A.path ⊆ range J.circle) := by
  classical
  obtain ⟨a,ha,b,hb,hab⟩ := htwo
  obtain ⟨l,hl,hwhole,hparts⟩ := exists_circle_arcs_avoiding_finite_set
    J.circle J.embedded (range J.circle ∩ T.seams) hfinite
    a b ha.1 hb.1 ha hb hab
  have havoid (A : SeamArc) (hA : A ∈ l) : Disjoint A.interior T.seams := by
    apply disjoint_left.mpr
    intro x hx hs
    have hp := hparts A hA
    exact disjoint_left.mp hp.2.2.2 hx
      ⟨hp.1 (A.interior_subset_range hx),hs⟩
  let arcs := l.filter (fun A => decide (A.interior ⊆ P.inside))
  have hmem (A : SeamArc) :
      A ∈ arcs ↔ A ∈ l ∧ A.interior ⊆ P.inside := by
    simp only [arcs,List.mem_filter,decide_eq_true_eq]
  refine ⟨arcs,?_,List.Pairwise.filter _ hl,?_,?_⟩
  · intro A hA
    have hm := (hmem A).mp hA
    have hp := hparts A hm.1
    exact ⟨A.range_subset_closure_interior.trans (closure_mono hm.2),
      hp.2.1.2,hp.2.2.1.2,havoid A hm.1⟩
  · intro x hx
    have hc : x ∈ arcCarrier l := hwhole.symm ▸ hx.1
    obtain ⟨A,hA,hxA⟩ := (mem_arcCarrier_iff l x).mp hc
    rcases SeamArc.range_point_cases A hxA with hi | he | he
    · rcases arc_interior_parent_side T A (havoid A hA) with hinside | houtside
      · exact Or.inr ((mem_arcCarrier_iff arcs x).mpr
          ⟨A,(hmem A).mpr ⟨hA,hinside⟩,hxA⟩)
      · have hn : x ∈ P.closedᶜ := (closed_compl P).symm ▸ houtside hi
        exact False.elim (hn hx.2)
    · exact Or.inl (he.symm ▸ (hparts A hA).2.1.2)
    · exact Or.inl (he.symm ▸ (hparts A hA).2.2.1.2)
  · intro A hA
    exact (hparts A ((hmem A).mp hA).1).1

/-- BI's insertion and whole-leaf capture now take only the actual finite
old-seam intersection and its two actual points, not an assumed segmentation. -/
theorem insert_finite_intersection_circle_and_capture {P : Cell}
    (T : Refinement P) (J : Cell)
    (hfinite : (range J.circle ∩ T.seams).Finite)
    (htwo : ∃ a ∈ range J.circle ∩ T.seams,
      ∃ b ∈ range J.circle ∩ T.seams, a ≠ b)
    (N O : Set BoundarySpace) (hNJ : N ⊆ J.inside) (hJO : J.closed ⊆ O) :
    ∃ U : Refinement P, Refinement.Extends T U ∧
      (∀ z ∈ N, R148OriginalInteriorLeafStars.closedStar U z ⊆ O) := by
  obtain ⟨arcs,harcs,hcompat,hcover,_⟩ :=
    exists_parent_seam_arcs_of_two_hits T J hfinite htwo
  obtain ⟨U,hTU,_,hstar⟩ := insert_finite_circle_segments_and_capture
    T J arcs harcs hcompat hcover N O hNJ hJO
  exact ⟨U,hTU,hstar⟩

end RauzyN4.R148FiniteCircleSegmentation
