import RauzyN4.R148CompoundPointedConsistency
import RauzyN4.R148RootBoundaryPunctureHomology
import RauzyN4.OriginalOrderedPuncturedInterfaceNDR
import DifferentialGeometry.Topology.Homology.MayerVietorisExactness
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ConnectedZeroHomology
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.TotallyDisconnectedZero
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Homotopy
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Piecewise

/-! Actual whole compound-root covers and puncture geometry.

Two exact whole original-root covers, their complete original interfaces,
the actual root-boundary marker coordinates, and puncture-avoiding interface
deformations.  The whole deleted unions are contractible by the genuine
root-boundary disk theorem.  This file does NOT infer H1 of an individual
compound member from that fact.  In particular, it does not assert a closed
Mayer--Vietoris theorem.  The remaining excision bridge is recorded separately.

No assertion that markerD belongs to K7 is used or made here.
-/

noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
open scoped unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Homology

namespace RauzyN4.R148CompoundRootCovers
open Coloured.Common Coloured.Common.Cofaces
open Coloured.Common.Cofaces.Faces Coloured.Common.Cofaces.Faces.Finite
open R148AffineRootMemberBoundary R148CompoundPointedConsistency
open R148RootBoundaryPunctureHomology
open PunctureGeometry.CompleteHitTower.SeamOrder

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000

private theorem branch_zero : branchAffine (0 : Z4) = H := by
  funext x
  simp only [branchAffine,proj_zero,zero_add]

/-- The repeated slots and all absorbed finite exits remain in this equality. -/
theorem K13_complete_two_child_image :
    Parents.K 13 = H '' (Parents.K 25 ∪ Parents.K 32) := by
  have hz : ∀ j : Fin 5, Parents.label 13 j = 0 := by
    intro j
    fin_cases j <;> decide +kernel
  have he (j : Fin 5) : Parents.piece 13 j =
      H '' Parents.K (ParentData.childParent 13 j) := by
    rw [Parents.piece,hz j,branch_zero]
  rw [Parents.K_equation]
  ext x
  constructor
  · intro hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    rw [he j] at hj
    obtain ⟨y,hy,hxy⟩ := hj
    refine ⟨y,?_,hxy⟩
    fin_cases j
    · exact Or.inl hy
    · exact Or.inr hy
    · exact Or.inl hy
    · exact Or.inl hy
    · exact Or.inl hy
  · rintro ⟨y,hy,hxy⟩
    rcases hy with hy | hy
    · apply mem_iUnion.mpr
      refine ⟨(0 : Fin 5),?_⟩
      rw [he]
      exact ⟨y,hy,hxy⟩
    · apply mem_iUnion.mpr
      refine ⟨(1 : Fin 5),?_⟩
      rw [he]
      exact ⟨y,hy,hxy⟩

theorem K15_complete_three_child_image :
    Parents.K 15 = H '' (Parents.K 27 ∪ (Parents.K 34 ∪ Parents.K 37)) := by
  have hz : ∀ j : Fin 5, Parents.label 15 j = 0 := by
    intro j
    fin_cases j <;> decide +kernel
  have he (j : Fin 5) : Parents.piece 15 j =
      H '' Parents.K (ParentData.childParent 15 j) := by
    rw [Parents.piece,hz j,branch_zero]
  rw [Parents.K_equation]
  ext x
  constructor
  · intro hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    rw [he j] at hj
    obtain ⟨y,hy,hxy⟩ := hj
    refine ⟨y,?_,hxy⟩
    fin_cases j
    · exact Or.inl hy
    · exact Or.inr (Or.inl hy)
    · exact Or.inr (Or.inr hy)
    · exact Or.inl hy
    · exact Or.inl hy
  · rintro ⟨y,hy,hxy⟩
    rcases hy with hy | hy | hy
    · apply mem_iUnion.mpr
      refine ⟨(0 : Fin 5),?_⟩
      rw [he]
      exact ⟨y,hy,hxy⟩
    · apply mem_iUnion.mpr
      refine ⟨(1 : Fin 5),?_⟩
      rw [he]
      exact ⟨y,hy,hxy⟩
    · apply mem_iUnion.mpr
      refine ⟨(2 : Fin 5),?_⟩
      rw [he]
      exact ⟨y,hy,hxy⟩

private theorem cancel_H_on_plane {A B : Set R4}
    (hA : A ⊆ stablePlane) (hB : B ⊆ stablePlane)
    (h : H '' A = H '' B) : A = B := by
  ext x
  constructor
  · intro hx
    have hh : H x ∈ H '' B := h ▸ (show H x ∈ H '' A from ⟨x,hx,rfl⟩)
    obtain ⟨y,hy,he⟩ := hh
    have hxy : y = x := H_injective_on_plane (hB hy) (hA hx) he
    exact hxy ▸ hy
  · intro hx
    have hh : H x ∈ H '' A := h.symm ▸ (show H x ∈ H '' B from ⟨x,hx,rfl⟩)
    obtain ⟨y,hy,he⟩ := hh
    have hxy : y = x := H_injective_on_plane (hA hy) (hB hx) he
    exact hxy ▸ hy

/-- A full original root, with no discretization or independent disk choice. -/
theorem K25_union_K32_eq_root10 :
    Parents.K 25 ∪ Parents.K 32 = rootContact 10 := by
  have hd := Parents.directCore_image (2 : Fin 4)
  change Parents.K 13 = H '' coreSet 7 at hd
  have hc : coreSet 7 = rootContact 10 := Noncut.baseCore_eq_root 4
  rw [hc] at hd
  exact cancel_H_on_plane
    (union_subset (Parents.K_plane 25) (Parents.K_plane 32))
    (rootContact_subset_plane 10) (K13_complete_two_child_image.symm.trans hd)

theorem K27_union_K34_union_K37_eq_root11 :
    Parents.K 27 ∪ (Parents.K 34 ∪ Parents.K 37) = rootContact 11 := by
  have hd := Parents.directCore_image (3 : Fin 4)
  change Parents.K 15 = H '' coreSet 9 at hd
  have hc : coreSet 9 = rootContact 11 := Noncut.baseCore_eq_root 5
  rw [hc] at hd
  exact cancel_H_on_plane
    (union_subset (Parents.K_plane 27)
      (union_subset (Parents.K_plane 34) (Parents.K_plane 37)))
    (rootContact_subset_plane 11) (K15_complete_three_child_image.symm.trans hd)

theorem root10_deleted_cover (q : R4) :
    (Parents.K 25 \ {q}) ∪ (Parents.K 32 \ {q}) = rootContact 10 \ {q} := by
  rw [← K25_union_K32_eq_root10]
  ext x
  simp only [mem_union,mem_sdiff,mem_singleton_iff]
  tauto

theorem root11_deleted_cover (q : R4) :
    (Parents.K 27 \ {q}) ∪ ((Parents.K 34 \ {q}) ∪ (Parents.K 37 \ {q})) =
      rootContact 11 \ {q} := by
  rw [← K27_union_K34_union_K37_eq_root11]
  ext x
  simp only [mem_union,mem_sdiff,mem_singleton_iff]
  tauto

private theorem placed_zero (p : OccurrenceData.ParentId) :
    placed (p,0) = Parents.K p := by
  ext x
  rw [placed_mem]
  simp only [proj_zero,sub_zero]

private theorem pair_intersection (p q : OccurrenceData.ParentId) (s : Data.StateId)
    (hc : SamePlacements (fullFamily [(p,0),(q,0)]) (Data.config s)) :
    Parents.K p ∩ Parents.K q = contact s := by
  rw [← joint_exact hc]
  ext x
  constructor
  · rintro ⟨hp,hq⟩
    refine ⟨Parents.K_plane p hp,?_⟩
    intro c hc
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl
    · simpa only [placed_zero] using hp
    · simpa only [placed_zero] using hq
  · rintro ⟨_,h⟩
    exact ⟨by simpa only [placed_zero] using h (p,0) (by simp),
      by simpa only [placed_zero] using h (q,0) (by simp)⟩

theorem K25_inter_K32_eq_arc35 :
    Parents.K 25 ∩ Parents.K 32 = ArcGeometry.originalArc 35 := by
  change Parents.K 25 ∩ Parents.K 32 = contact 129
  exact pair_intersection 25 32 129 (by decide +kernel)

def root11JointPoint : R4 := Coloured.Kernel.rationalPoint ![-2,-2,-2,-2]

theorem K27_inter_K34_eq_singleton :
    Parents.K 27 ∩ Parents.K 34 = {root11JointPoint} := by
  rw [pair_intersection 27 34 131 (by decide +kernel),
    contact_singleton (by decide +kernel : (131 : Data.StateId) ∈ Data.singletonIds)]
  rfl

theorem K27_inter_K37_eq_arc38 :
    Parents.K 27 ∩ Parents.K 37 = ArcGeometry.originalArc 38 := by
  change Parents.K 27 ∩ Parents.K 37 = contact 135
  exact pair_intersection 27 37 135 (by decide +kernel)

theorem K34_inter_K37_eq_arc57 :
    Parents.K 34 ∩ Parents.K 37 = ArcGeometry.originalArc 57 := by
  change Parents.K 34 ∩ Parents.K 37 = contact 179
  exact pair_intersection 34 37 179 (by decide +kernel)

theorem root11JointPoint_eq_arc38_left :
    root11JointPoint = ArcGeometry.point 38 0 := rfl

theorem root11JointPoint_eq_arc57_right :
    root11JointPoint = ArcGeometry.point 57 1 := rfl

private theorem original_arc_endpoint_mem (a : ArcData.ArcId) (k : Fin 2) :
    ArcGeometry.point a k ∈ ArcGeometry.originalArc a := by
  rw [← ArcGeometry.originalArcHomeomorph_endpoints a k]
  exact (ArcGeometry.originalArcHomeomorph a (VariableZipper.endParam k)).property

/-- The first interface for the useful TWO-stage grouping is a whole arc. -/
theorem root11_first_group_interface :
    Parents.K 27 ∩ (Parents.K 34 ∪ Parents.K 37) = ArcGeometry.originalArc 38 := by
  rw [inter_union_distrib_left,K27_inter_K34_eq_singleton,K27_inter_K37_eq_arc38]
  apply union_eq_right.mpr
  apply singleton_subset_iff.mpr
  rw [root11JointPoint_eq_arc38_left]
  exact original_arc_endpoint_mem 38 0

theorem root11_alternative_order_interface :
    (Parents.K 27 ∪ Parents.K 34) ∩ Parents.K 37 =
      ArcGeometry.originalArc 38 ∪ ArcGeometry.originalArc 57 := by
  rw [union_inter_distrib_right,K27_inter_K37_eq_arc38,K34_inter_K37_eq_arc57]

theorem root11_triple_intersection :
    (Parents.K 27 ∩ Parents.K 34) ∩ Parents.K 37 = {root11JointPoint} := by
  rw [K27_inter_K34_eq_singleton]
  apply inter_eq_left.mpr
  apply singleton_subset_iff.mpr
  have hx : root11JointPoint ∈ ArcGeometry.originalArc 38 := by
    rw [root11JointPoint_eq_arc38_left]
    exact original_arc_endpoint_mem 38 0
  rw [← K27_inter_K37_eq_arc38] at hx
  exact hx.2

/-- The intermediate WHOLE union is actual canonical carrier row 0005. -/
theorem root11_right_group_tietze :
    TietzeExtension.{0,0} ↥(Parents.K 34 ∪ Parents.K 37) := by
  have he : OriginalExtensor.family.K known_0005.id =
      Parents.K 34 ∪ Parents.K 37 := by
    change carrier (Table.row known_0005.id).members = _
    rw [known_0005.binding]
    have hm : known_0005.value.members = [(34,0),(37,0)] := by decide +kernel
    rw [hm]
    ext x
    constructor
    · intro hx
      obtain ⟨c,hc,hx⟩ := mem_iUnion₂.mp hx
      simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hc
      rcases hc with rfl | rfl
      · exact Or.inl (by simpa only [placed_zero] using hx)
      · exact Or.inr (by simpa only [placed_zero] using hx)
    · intro hx
      rcases hx with hx | hx
      · exact mem_iUnion₂.mpr ⟨(34,0),by simp,by simpa only [placed_zero] using hx⟩
      · exact mem_iUnion₂.mpr ⟨(37,0),by simp,by simpa only [placed_zero] using hx⟩
  rw [← he]
  exact OriginalExtensor.all_original_carriers_tietze known_0005.id

theorem root10_marked_union_puncture_contractible (q : R4)
    (hq : q ∈ rootPerimeter 10) :
    ContractibleSpace ↥((Parents.K 25 ∪ Parents.K 32) \ {q}) := by
  rw [K25_union_K32_eq_root10]
  exact rootContact_boundary_puncture_contractible 10 q hq

theorem root11_marked_union_puncture_contractible (q : R4)
    (hq : q ∈ rootPerimeter 11) :
    ContractibleSpace ↥((Parents.K 27 ∪ (Parents.K 34 ∪ Parents.K 37)) \ {q}) := by
  rw [K27_union_K34_union_K37_eq_root11]
  exact rootContact_boundary_puncture_contractible 11 q hq

theorem root10_markerA_deleted_union_H1_zero :
    IsZero (integralSingularHomology 1
      ↥((Parents.K 25 ∪ Parents.K 32) \ {markerA})) := by
  letI := root10_marked_union_puncture_contractible markerA markerA_mem_root10_perimeter
  letI := integralSingularHomology_subsingleton_of_contractible 1 (by decide)
    ↥((Parents.K 25 ∪ Parents.K 32) \ {markerA})
  exact ModuleCat.isZero_of_subsingleton _

theorem root10_markerB_deleted_union_H1_zero :
    IsZero (integralSingularHomology 1
      ↥((Parents.K 25 ∪ Parents.K 32) \ {markerB})) := by
  letI := root10_marked_union_puncture_contractible markerB markerB_mem_root10_perimeter
  letI := integralSingularHomology_subsingleton_of_contractible 1 (by decide)
    ↥((Parents.K 25 ∪ Parents.K 32) \ {markerB})
  exact ModuleCat.isZero_of_subsingleton _

theorem root11_markerD_deleted_union_H1_zero :
    IsZero (integralSingularHomology 1
      ↥((Parents.K 27 ∪ (Parents.K 34 ∪ Parents.K 37)) \ {markerD})) := by
  letI := root11_marked_union_puncture_contractible markerD markerD_mem_root11_perimeter
  letI := integralSingularHomology_subsingleton_of_contractible 1 (by decide)
    ↥((Parents.K 27 ∪ (Parents.K 34 ∪ Parents.K 37)) \ {markerD})
  exact ModuleCat.isZero_of_subsingleton _

/-- Literal pointed transport for K36; this asserts no value of its H1. -/
def K32K36Homeomorph : ↥(Parents.K 32) ≃ₜ ↥(Parents.K 36) :=
  (ExtensorModels.affineImageHomeomorph (Parents.K 32) (Parents.K_plane 32) shift0).trans
    (Homeomorph.setCongr K36_single_full.symm)

theorem K32K36Homeomorph_marker :
    K32K36Homeomorph ⟨markerA,markerA_mem_K32⟩ = ⟨markerD,markerD_mem_K36⟩ := by
  apply Subtype.ext
  exact branch0_markerA

def K32K36PunctureHomeomorph :
    ↥({(⟨markerA,markerA_mem_K32⟩ : Parents.K 32)}ᶜ : Set (Parents.K 32)) ≃ₜ
    ↥({(⟨markerD,markerD_mem_K36⟩ : Parents.K 36)}ᶜ : Set (Parents.K 36)) := by
  refine K32K36Homeomorph.subtype (fun x => ?_)
  change x ≠ ⟨markerA,markerA_mem_K32⟩ ↔ K32K36Homeomorph x ≠ ⟨markerD,markerD_mem_K36⟩
  rw [← K32K36Homeomorph_marker]
  constructor
  · intro hx he
    exact hx (K32K36Homeomorph.injective he)
  · intro hx he
    exact hx (congrArg K32K36Homeomorph he)

abbrev CompoundMarkId := Fin 4

def compoundParent : CompoundMarkId → OccurrenceData.ParentId := ![32,32,36,37]

def compoundNumerator : CompoundMarkId → Z4 :=
  ![markerNumeratorA,markerNumeratorB,markerNumeratorD,markerNumeratorD]

def compoundMarker (m : CompoundMarkId) : R4 :=
  Coloured.Kernel.rationalPoint (compoundNumerator m)

/-- A finite ORIGINAL-plan check, retaining row.common and every placement. -/
theorem compound_normalized_marker_classification :
    ∀ D ∈ plans, ∀ a : Index D,
      (D.cell a).1 ∈ ({32,36,37} : Finset OccurrenceData.ParentId) →
      ∃ m : CompoundMarkId, (D.cell a).1 = compoundParent m ∧
        Data.pointNum D.row.value.common - (3 : ℤ) • (D.cell a).2 = compoundNumerator m := by
  decide +kernel

theorem compoundMarker_mem_parent (m : CompoundMarkId) :
    compoundMarker m ∈ Parents.K (compoundParent m) := by
  fin_cases m
  · exact markerA_mem_K32
  · exact markerB_mem_K32
  · exact markerD_mem_K36
  · exact markerD_mem_K37

/-- This is a whole-parent translation homeomorphism, not a finite-point map. -/
def actualCompoundPlacedHomeomorph (m : CompoundMarkId) (c : Cell)
    (hp : c.1 = compoundParent m) :
    ↥(Parents.K (compoundParent m)) ≃ₜ ↥(placed c) :=
  ((vectorTranslate (proj c.2)).image (Parents.K (compoundParent m))).trans
    (Homeomorph.setCongr (congrArg placed
      (show c = (compoundParent m,c.2) from Prod.ext hp rfl)).symm)

theorem actualCompoundPlacedHomeomorph_val (m : CompoundMarkId) (c : Cell)
    (hp : c.1 = compoundParent m) (x : Parents.K (compoundParent m)) :
    (actualCompoundPlacedHomeomorph m c hp x : R4) = proj c.2 + x := rfl

/-- Pointed complete models for exactly the remaining parent types.
This records actual transport only, not punctured-member homology. -/
theorem exists_marked_compound_parent_homeomorph
    (D : Plan) (hD : D ∈ plans) (a : Index D)
    (hp : (D.cell a).1 ∈ ({32,36,37} : Finset OccurrenceData.ParentId)) :
    ∃ m : CompoundMarkId,
      ∃ e : ↥(Parents.K (compoundParent m)) ≃ₜ ↥(placed (D.cell a)),
        e ⟨compoundMarker m,compoundMarker_mem_parent m⟩ = D.memberPoint hD a := by
  obtain ⟨m,hm,hn⟩ := compound_normalized_marker_classification D hD a hp
  let e := actualCompoundPlacedHomeomorph m (D.cell a) hm
  refine ⟨m,e,?_⟩
  apply Subtype.ext
  change proj (D.cell a).2 + compoundMarker m = D.marker
  have ht : compoundMarker m = D.marker - proj (D.cell a).2 := by
    change Coloured.Kernel.rationalPoint (compoundNumerator m) = _
    rw [← hn]
    exact rationalPoint_difference _ _
  rw [ht]
  abel

/-! The interface computation below retains BOTH components if a deleted
point is in the interior of an arc.  No H0 connectedness is inferred. -/

private def ambientPunctureHomeomorph {X : Type} [TopologicalSpace X]
    (A : Set X) (q : A) : ↥({q}ᶜ : Set A) ≃ₜ ↥(A \ {q.val}) where
  toFun x := ⟨x.val.val,x.val.property,by
    intro he
    exact x.property (Subtype.ext he)⟩
  invFun x := ⟨⟨x.val,x.property.1⟩,by
    intro he
    exact x.property.2 (congrArg Subtype.val he)⟩
  left_inv x := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv x := by apply Subtype.ext; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem convex_real_H1_subsingleton (A : Set ℝ) (hA : Convex ℝ A) :
    Subsingleton (integralSingularHomology 1 A) := by
  by_cases hn : A.Nonempty
  · letI : ContractibleSpace A := hA.contractibleSpace hn
    exact integralSingularHomology_subsingleton_of_contractible 1 (by decide) A
  · letI : IsEmpty A := ⟨fun x => hn ⟨x.val,x.property⟩⟩
    exact integralSingularHomology_subsingleton_of_totallyDisconnected 1 (by decide) A

/-- The two convex, disjoint OPEN sides cover the actual deleted interval. -/
theorem interval_puncture_H1_subsingleton (q : ℝ) :
    Subsingleton (integralSingularHomology 1 ↥(Icc (0 : ℝ) 1 \ {q})) := by
  let X := ↥(Icc (0 : ℝ) 1 \ {q})
  let U : Set X := {x | (x : ℝ) < q}
  let V : Set X := {x | q < (x : ℝ)}
  have hU : IsOpen U := isOpen_lt continuous_subtype_val continuous_const
  have hV : IsOpen V := isOpen_lt continuous_const continuous_subtype_val
  have hcover : ∀ x : X, x ∈ U ∨ x ∈ V := by
    intro x
    have hn : (x : ℝ) ≠ q := x.property.2
    exact lt_or_gt_of_ne hn
  let eU : U ≃ₜ ↥(Icc (0 : ℝ) 1 ∩ Iio q) := {
    toFun := fun x => ⟨(x.val : ℝ),x.val.property.1,x.property⟩
    invFun := fun x => ⟨⟨x.val,x.property.1,by
      intro he
      exact (ne_of_lt x.property.2) he⟩,x.property.2⟩
    left_inv := by intro x; apply Subtype.ext; apply Subtype.ext; rfl
    right_inv := by intro x; apply Subtype.ext; rfl
    continuous_toFun := by
      apply Continuous.subtype_mk
      exact (continuous_subtype_val : Continuous (fun x : X => (x : ℝ))).comp
        (continuous_subtype_val : Continuous (fun x : U => (x.val : X)))
    continuous_invFun := by fun_prop }
  let eV : V ≃ₜ ↥(Icc (0 : ℝ) 1 ∩ Ioi q) := {
    toFun := fun x => ⟨(x.val : ℝ),x.val.property.1,x.property⟩
    invFun := fun x => ⟨⟨x.val,x.property.1,by
      intro he
      exact (ne_of_gt x.property.2) he⟩,x.property.2⟩
    left_inv := by intro x; apply Subtype.ext; apply Subtype.ext; rfl
    right_inv := by intro x; apply Subtype.ext; rfl
    continuous_toFun := by
      apply Continuous.subtype_mk
      exact (continuous_subtype_val : Continuous (fun x : X => (x : ℝ))).comp
        (continuous_subtype_val : Continuous (fun x : V => (x.val : X)))
    continuous_invFun := by fun_prop }
  letI := convex_real_H1_subsingleton (Icc (0 : ℝ) 1 ∩ Iio q)
    ((convex_Icc (𝕜 := ℝ) 0 1).inter (convex_Iio (𝕜 := ℝ) q))
  letI := convex_real_H1_subsingleton (Icc (0 : ℝ) 1 ∩ Ioi q)
    ((convex_Icc (𝕜 := ℝ) 0 1).inter (convex_Ioi (𝕜 := ℝ) q))
  let eu := integralSingularHomologyHomotopyEquiv 1 eU.toHomotopyEquiv
  let ev := integralSingularHomologyHomotopyEquiv 1 eV.toHomotopyEquiv
  have hssU : Subsingleton (integralSingularHomology 1 U) :=
    ⟨fun a b => eu.injective (Subsingleton.elim _ _)⟩
  have hssV : Subsingleton (integralSingularHomology 1 V) :=
    ⟨fun a b => ev.injective (Subsingleton.elim _ _)⟩
  letI : IsEmpty ↥(U ∩ V) := ⟨fun x =>
    (lt_asymm (show (x.val : ℝ) < q from x.property.1)
      (show q < (x.val : ℝ) from x.property.2)).elim⟩
  let ei := integralTotallyDisconnectedZeroEquiv (X := ↥(U ∩ V))
  have hssI : Subsingleton (integralSingularHomology 0 (U ∩ V : Set X)) :=
    ⟨fun a b => ei.injective (Subsingleton.elim _ _)⟩
  let δ := singularMayerVietorisConnectingMap integralSingularCoefficients
    (TopCat.of X) U V hU hV hcover 0
  have hz : ∀ z : integralSingularHomology 1 X, z = 0 := by
    intro z
    have hd : δ z = 0 := by
      change (δ z : integralSingularHomology 0 ↥(U ∩ V)) = 0
      exact @Subsingleton.elim _ hssI _ _
    obtain ⟨w,hw⟩ := (singularMayerVietoris_exact_connecting integralSingularCoefficients
      (TopCat.of X) U V hU hV hcover 0 z).mp hd
    have hw0 : w = 0 := by
      change (w : integralSingularHomology 1 U × integralSingularHomology 1 V) = 0
      exact Prod.ext (@Subsingleton.elim _ hssU _ _)
        (@Subsingleton.elim _ hssV _ _)
    rw [hw0,map_zero] at hw
    exact hw.symm
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

/-- ANY actual point may be removed; the parameter need not be an endpoint. -/
theorem original_arc_puncture_H1_zero (a : ArcData.ArcId) (q : R4) :
    IsZero (integralSingularHomology 1 ↥(ArcGeometry.originalArc a \ {q})) := by
  classical
  let e := ArcGeometry.originalArcHomeomorph a
  by_cases hq : q ∈ ArcGeometry.originalArc a
  · let qA : ArcGeometry.originalArc a := ⟨q,hq⟩
    let qI : unitInterval := e.symm qA
    let ep : ↥({qI}ᶜ : Set unitInterval) ≃ₜ
        ↥({qA}ᶜ : Set (ArcGeometry.originalArc a)) := by
      refine e.subtype (fun x => ?_)
      change x ≠ qI ↔ e x ≠ qA
      constructor
      · intro hx he
        exact hx (e.injective (he.trans (e.apply_symm_apply qA).symm))
      · intro hx he
        exact hx ((congrArg e he).trans (e.apply_symm_apply qA))
    let E : ↥(Icc (0 : ℝ) 1 \ {qI.val}) ≃ₜ
        ↥(ArcGeometry.originalArc a \ {q}) :=
      (ambientPunctureHomeomorph (Icc (0 : ℝ) 1) qI).symm.trans
        (ep.trans (ambientPunctureHomeomorph (ArcGeometry.originalArc a) qA))
    letI := interval_puncture_H1_subsingleton qI.val
    let EH := integralSingularHomologyHomotopyEquiv 1 E.symm.toHomotopyEquiv
    letI : Subsingleton (integralSingularHomology 1
        ↥(ArcGeometry.originalArc a \ {q})) :=
      ⟨fun x y => EH.injective (Subsingleton.elim _ _)⟩
    exact ModuleCat.isZero_of_subsingleton _
  · have he : ArcGeometry.originalArc a \ {q} = ArcGeometry.originalArc a := by
      ext x
      constructor
      · exact fun hx => hx.1
      · intro hx
        exact ⟨hx,fun he => hq (he ▸ hx)⟩
    rw [he]
    letI : ContractibleSpace unitInterval :=
      (convex_Icc (𝕜 := ℝ) 0 1).contractibleSpace ⟨0,by norm_num⟩
    letI : ContractibleSpace (ArcGeometry.originalArc a) := e.symm.contractibleSpace
    letI := integralSingularHomology_subsingleton_of_contractible 1 (by decide)
      (ArcGeometry.originalArc a)
    exact ModuleCat.isZero_of_subsingleton _

theorem root10_deleted_interface_H1_zero (q : R4) :
    IsZero (integralSingularHomology 1 ↥((Parents.K 25 ∩ Parents.K 32) \ {q})) := by
  rw [K25_inter_K32_eq_arc35]
  exact original_arc_puncture_H1_zero 35 q

theorem root11_first_deleted_interface_H1_zero (q : R4) :
    IsZero (integralSingularHomology 1
      ↥((Parents.K 27 ∩ (Parents.K 34 ∪ Parents.K 37)) \ {q})) := by
  rw [root11_first_group_interface]
  exact original_arc_puncture_H1_zero 38 q

theorem root11_second_deleted_interface_H1_zero (q : R4) :
    IsZero (integralSingularHomology 1 ↥((Parents.K 34 ∩ Parents.K 37) \ {q})) := by
  rw [K34_inter_K37_eq_arc57]
  exact original_arc_puncture_H1_zero 57 q

/-! Actual NDR data for these particular whole-root covers.  Unlike the
ordered-plan endpoint specialization, the deleted parameter here is arbitrary.
The generic intermediate lemma is private; every public cover-side input below
has its whole compactness, whole AE structure and whole interface inclusion
constructed from the original sets. -/

def deletedArcInterface (S : Set R4) (q : S) (a : ArcData.ArcId) :
    Set ({q}ᶜ : Set S) := {x | x.val.val ∈ ArcGeometry.originalArc a}

private theorem deletedArcInterface_closed (S : Set R4) (q : S) (a : ArcData.ArcId) :
    IsClosed (deletedArcInterface S q a) :=
  (contact_compact (ArcData.arcId a)).isClosed.preimage (by fun_prop)

private theorem whole_arc_punctured_deformation (S : Set R4) (hS : IsCompact S)
    [TietzeExtension.{0,0} S] (a : ArcData.ArcId)
    (hCS : ArcGeometry.originalArc a ⊆ S) (q : S) :
    ∃ K : C(I × ({q}ᶜ : Set S),({q}ᶜ : Set S)),
      (∀ x, K (0,x) = x) ∧
      (∀ x ∈ deletedArcInterface S q a, ∀ t : I, K (t,x) = x) ∧
      ∃ V : Set ({q}ᶜ : Set S), IsOpen V ∧ deletedArcInterface S q a ⊆ V ∧
        ∀ x ∈ V, K (1,x) ∈ deletedArcInterface S q a := by
  let C := ArcGeometry.originalArc a
  letI : TietzeExtension.{0,0} unitInterval := ExtensorModels.interval_tietze
  letI : TietzeExtension.{0,0} C :=
    ExtensorModels.homeomorph_transfer (ArcGeometry.originalArcHomeomorph a).symm
  obtain ⟨rS,hrS⟩ := compact_absolute_retraction S hS
  obtain ⟨rC,hrC⟩ := compact_absolute_retraction C (contact_compact (ArcData.arcId a))
  let r : C(S,S) := {
    toFun := fun x => ⟨(rC x.val).val,hCS (rC x.val).property⟩
    continuous_toFun := by fun_prop }
  let H : (ContinuousMap.id S).Homotopy r := {
    toFun := fun tx => rS
      ((1 - (tx.1 : ℝ)) • tx.2.val + (tx.1 : ℝ) • (rC tx.2.val).val)
    continuous_toFun := by fun_prop
    map_zero_left := by
      intro x
      change rS ((1 - (0 : ℝ)) • x.val + (0 : ℝ) • (rC x.val).val) = x
      simpa only [sub_zero,one_smul,zero_smul,add_zero] using hrS x
    map_one_left := by
      intro x
      change rS ((1 - (1 : ℝ)) • x.val + (1 : ℝ) • (rC x.val).val) =
        (⟨(rC x.val).val,hCS (rC x.val).property⟩ : S)
      simpa only [sub_self,zero_smul,one_smul,zero_add] using
        hrS (⟨(rC x.val).val,hCS (rC x.val).property⟩ : S) }
  apply punctured_interface_deformation q r H (deletedArcInterface S q a)
    (deletedArcInterface_closed S q a)
  · intro x hx t
    let z : C := ⟨x.val.val,hx⟩
    change rS ((1 - (t : ℝ)) • z.val + (t : ℝ) • (rC z.val).val) = x.val
    rw [hrC z,← add_smul,sub_add_cancel,one_smul]
    exact hrS x.val
  · intro x hx
    have hn : r x.val ≠ q := by
      intro he
      exact hx 1 ((H.map_one_left x.val).trans he)
    refine ⟨⟨r x.val,hn⟩,?_,rfl⟩
    exact (rC x.val.val).property

private theorem whole_arc_punctured_ndr (S : Set R4) (hS : IsCompact S)
    [TietzeExtension.{0,0} S] (a : ArcData.ArcId)
    (hCS : ArcGeometry.originalArc a ⊆ S) (q : S) :
    ∃ u : C(({q}ᶜ : Set S),I),
    ∃ K : C(I × ({q}ᶜ : Set S),({q}ᶜ : Set S)),
      (∀ x, u x = 0 ↔ x ∈ deletedArcInterface S q a) ∧
      (∀ x, K (0,x) = x) ∧
      (∀ x ∈ deletedArcInterface S q a, ∀ t : I, K (t,x) = x) ∧
      (∀ x, (u x : ℝ) < 1 → K (1,x) ∈ deletedArcInterface S q a) := by
  obtain ⟨K,hK0,hfix,V,hV,hSV,hend⟩ :=
    whole_arc_punctured_deformation S hS a hCS q
  let F := deletedArcInterface S q a
  have hF : IsClosed F := deletedArcInterface_closed S q a
  have hFn : F.Nonempty := by
    let c0 : S := ⟨ArcGeometry.point a 0,hCS (original_arc_endpoint_mem a 0)⟩
    let c1 : S := ⟨ArcGeometry.point a 1,hCS (original_arc_endpoint_mem a 1)⟩
    by_cases h0 : c0 = q
    · have h1 : c1 ≠ q := by
        intro he
        have hv : ArcGeometry.point a 0 = ArcGeometry.point a 1 :=
          congrArg Subtype.val (h0.trans he.symm)
        exact ArcData.end_ne_checked a (certified_rationalPoint_injective hv)
      exact ⟨⟨c1,h1⟩,original_arc_endpoint_mem a 1⟩
    · exact ⟨⟨c0,h0⟩,original_arc_endpoint_mem a 0⟩
  obtain ⟨f,hfF,hfV,hfb⟩ := exists_continuous_zero_one_of_isClosed hF
    hV.isClosed_compl (disjoint_compl_right_iff_subset.mpr hSV)
  let u : C(({q}ᶜ : Set S),I) := {
    toFun := fun x => ⟨min 1 (Metric.infDist x F + f x),by
      exact ⟨le_min (by norm_num) (add_nonneg Metric.infDist_nonneg (hfb x).1),
        min_le_left _ _⟩⟩
    continuous_toFun := by fun_prop }
  refine ⟨u,K,?_,hK0,hfix,?_⟩
  · intro x
    constructor
    · intro he
      have he' := congrArg Subtype.val he
      change min 1 (Metric.infDist x F + f x) = 0 at he'
      have hsum : Metric.infDist x F + f x = 0 := by
        rcases min_eq_iff.mp he' with ⟨heq,_⟩ | ⟨heq,_⟩
        · norm_num at heq
        · exact heq
      apply (hF.mem_iff_infDist_zero hFn).mpr
      have hf := (hfb x).1
      have hd : 0 ≤ Metric.infDist x F := Metric.infDist_nonneg
      linarith
    · intro hx
      apply Subtype.ext
      change min 1 (Metric.infDist x F + f x) = 0
      rw [Metric.infDist_zero_of_mem hx,hfF hx]
      norm_num
  · intro x hx
    apply hend x
    by_contra hv
    have hf : f x = (1 : ℝ) := hfV hv
    have hd : 0 ≤ Metric.infDist x F := Metric.infDist_nonneg
    change min 1 (Metric.infDist x F + f x) < 1 at hx
    rw [hf,min_eq_left (by linarith)] at hx
    exact lt_irrefl _ hx

/-- Two root10 sides, two first-stage root11 sides, and two second-stage sides. -/
abbrev RootCoverSide := Fin 6

def rootCoverSide : RootCoverSide → Set R4 :=
  ![Parents.K 25,Parents.K 32,Parents.K 27,Parents.K 34 ∪ Parents.K 37,
    Parents.K 34,Parents.K 37]

def rootCoverInterface : RootCoverSide → ArcData.ArcId := ![35,35,38,38,57,57]

theorem rootCoverSide_compact (i : RootCoverSide) : IsCompact (rootCoverSide i) := by
  fin_cases i
  · exact Parents.K_compact 25
  · exact Parents.K_compact 32
  · exact Parents.K_compact 27
  · exact (Parents.K_compact 34).union (Parents.K_compact 37)
  · exact Parents.K_compact 34
  · exact Parents.K_compact 37

theorem rootCoverSide_tietze (i : RootCoverSide) :
    TietzeExtension.{0,0} (rootCoverSide i) := by
  fin_cases i
  · exact ordered_parent_tietze 25 (by decide +kernel)
  · exact ordered_parent_tietze 32 (by decide +kernel)
  · exact ordered_parent_tietze 27 (by decide +kernel)
  · exact root11_right_group_tietze
  · exact ordered_parent_tietze 34 (by decide +kernel)
  · exact ordered_parent_tietze 37 (by decide +kernel)

theorem rootCoverInterface_subset (i : RootCoverSide) :
    ArcGeometry.originalArc (rootCoverInterface i) ⊆ rootCoverSide i := by
  fin_cases i
  · change ArcGeometry.originalArc 35 ⊆ Parents.K 25
    rw [← K25_inter_K32_eq_arc35]
    exact inter_subset_left
  · change ArcGeometry.originalArc 35 ⊆ Parents.K 32
    rw [← K25_inter_K32_eq_arc35]
    exact inter_subset_right
  · change ArcGeometry.originalArc 38 ⊆ Parents.K 27
    rw [← root11_first_group_interface]
    exact inter_subset_left
  · change ArcGeometry.originalArc 38 ⊆ Parents.K 34 ∪ Parents.K 37
    rw [← root11_first_group_interface]
    exact inter_subset_right
  · change ArcGeometry.originalArc 57 ⊆ Parents.K 34
    rw [← K34_inter_K37_eq_arc57]
    exact inter_subset_left
  · change ArcGeometry.originalArc 57 ⊆ Parents.K 37
    rw [← K34_inter_K37_eq_arc57]
    exact inter_subset_right

/-- The actual six sides have NDR data for EVERY deleted member point.
No arc endpoint, punctured-H0 or punctured-H1 input is required. -/
theorem root_cover_punctured_interface_NDR (i : RootCoverSide) (q : rootCoverSide i) :
    ∃ u : C(({q}ᶜ : Set (rootCoverSide i)),I),
    ∃ K : C(I × ({q}ᶜ : Set (rootCoverSide i)),({q}ᶜ : Set (rootCoverSide i))),
      (∀ x, u x = 0 ↔ x ∈ deletedArcInterface (rootCoverSide i) q (rootCoverInterface i)) ∧
      (∀ x, K (0,x) = x) ∧
      (∀ x ∈ deletedArcInterface (rootCoverSide i) q (rootCoverInterface i),
        ∀ t : I, K (t,x) = x) ∧
      (∀ x, (u x : ℝ) < 1 →
        K (1,x) ∈ deletedArcInterface (rootCoverSide i) q (rootCoverInterface i)) := by
  letI := rootCoverSide_tietze i
  exact whole_arc_punctured_ndr (rootCoverSide i) (rootCoverSide_compact i)
    (rootCoverInterface i) (rootCoverInterface_subset i) q

end RauzyN4.R148CompoundRootCovers
