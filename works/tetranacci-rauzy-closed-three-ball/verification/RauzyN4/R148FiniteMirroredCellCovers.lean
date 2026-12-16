import RauzyN4.R148JordanRefinementTree
import RauzyN4.R148MirroredCrosscutBoundaries
import DifferentialGeometry.Topology.PlanarJordan.PathConnected
import DifferentialGeometry.Topology.PlanarJordan.Transport
import Mathlib.Data.Fintype.Sum

/-!
Finite reference realizations of actual binary Jordan-cell trees.  Only
the entire original boundary correspondence is supplied.  Reference cuts
are constructed at their prescribed endpoints in the genuine plane;
the whole skeleton is pasted recursively, including every old seam.

This file neither identifies an abstract Cell with a planar disk nor
asserts that the resulting reference meshes tend to zero.
-/

noncomputable section
open Set Topology
open DifferentialGeometry.Topology

namespace RauzyN4.R148FiniteMirroredCellCovers
open R148FiniteJordanProtection R148ProtectedJordanSubdivision
open R148JordanRefinementTree R148ClosedSplitGeometry
open R148CrosscutBoundaryExtension R148MarkedCircleCorrespondence
open R148MirroredCrosscutBoundaries

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option maxRecDepth 6000

/-! Prescribed planar cuts, with no supplied cut certificate. -/

/-- The whole diagonal, with its original unit-interval parameter. -/
def modelDiagonal : Path Schoenflies.cornerNE Schoenflies.cornerSW where
  toFun t := (1 - (t : ℝ)) • Schoenflies.cornerNE + (t : ℝ) • Schoenflies.cornerSW
  continuous_toFun := ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
    (continuous_subtype_val.smul continuous_const)
  source' := by simp
  target' := by simp

theorem modelDiagonal_coord (t : unitInterval) (i : Fin 2) :
    modelDiagonal t i = 1 - 2 * (t : ℝ) := by
  fin_cases i <;>
    simp [modelDiagonal,Schoenflies.cornerNE,Schoenflies.cornerSW,Schoenflies.Plane.mk,
      smul_eq_mul] <;> ring

theorem modelDiagonal_embedded : IsClosedEmbedding modelDiagonal := by
  have hi : Function.Injective modelDiagonal := by
    intro s t he
    have hh := congrArg (fun p : Schoenflies.Plane => p 0) he
    rw [modelDiagonal_coord,modelDiagonal_coord] at hh
    apply Subtype.ext
    linarith
  exact IsClosedEmbedding.of_continuous_injective_isClosedMap
    modelDiagonal.continuous hi modelDiagonal.continuous.isClosedMap

theorem modelDiagonal_inside (t : unitInterval) (h₀ : t ≠ 0) (h₁ : t ≠ 1) :
    modelDiagonal t ∈ Schoenflies.inside Schoenflies.modelCurve := by
  have ht₀ : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (by
    intro he
    exact h₀ (Subtype.ext he.symm))
  have ht₁ : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (by
    intro he
    exact h₁ (Subtype.ext he))
  apply Schoenflies.InitialData.openSquare_subset_inside_modelCurve
  apply Schoenflies.mem_openSquare_zero_one.mpr
  change max |modelDiagonal t 0| |modelDiagonal t 1| < 1
  rw [modelDiagonal_coord,modelDiagonal_coord,max_self]
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

/-- A genuine planar Jordan curve admits an embedded inside cut at any two
specified distinct boundary points.  Only the planar relative Schoenflies
theorem is used; the abstract source Cell plays no role here. -/
theorem exists_prescribed_planar_crosscut
    (k : C(loopCircle,Schoenflies.Plane)) (hk : IsClosedEmbedding k)
    (a b : Schoenflies.Plane) (ha : a ∈ range k) (hb : b ∈ range k) (hab : a ≠ b) :
    ∃ η : Path a b, IsClosedEmbedding η ∧
      (∀ t : unitInterval, t ≠ 0 → t ≠ 1 → η t ∈ Schoenflies.inside (range k)) ∧
      range η ∩ range k = {a,b} := by
  have hJ : Schoenflies.IsJordanCurve (range k) :=
    DifferentialGeometry.Topology.PlanarJordan.isJordanCurve_range_of_isEmbedding_addCircle
      (by norm_num : (1 : ℝ) ≠ 0) hk.isEmbedding
  obtain ⟨q⟩ := hJ.homeomorph_modelCurve
  let j : C(loopCircle,Schoenflies.Plane) :=
    { toFun := fun t => (q ⟨k t,mem_range_self t⟩ : Schoenflies.Plane)
      continuous_toFun := continuous_subtype_val.comp
        (q.continuous.comp (k.continuous.subtype_mk (fun t => mem_range_self t))) }
  have hj : IsClosedEmbedding j := by
    have hi : Function.Injective j := by
      intro s t he
      exact hk.injective (congrArg Subtype.val (q.injective (Subtype.ext he)))
    exact IsClosedEmbedding.of_continuous_injective_isClosedMap
      j.continuous hi j.continuous.isClosedMap
  have hr : range j = Schoenflies.modelCurve := by
    apply Subset.antisymm
    · rintro y ⟨t,rfl⟩
      exact (q ⟨k t,mem_range_self t⟩).property
    · intro y hy
      obtain ⟨x,hx⟩ := q.surjective ⟨y,hy⟩
      obtain ⟨t,ht⟩ := x.property
      refine ⟨t,?_⟩
      have he : (⟨k t,mem_range_self t⟩ : ↥(range k)) = x := Subtype.ext ht
      exact congrArg Subtype.val ((congrArg q he).trans hx)
  have hne : Schoenflies.cornerNE ∈ range j := hr.symm ▸ Schoenflies.cornerNE_mem_modelCurve
  have hsw : Schoenflies.cornerSW ∈ range j := by
    rw [hr,Schoenflies.modelCurve]
    norm_num [Schoenflies.cornerSW,Schoenflies.Plane.supNorm,Schoenflies.Plane.mk]
  have hns : Schoenflies.cornerNE ≠ Schoenflies.cornerSW := by
    intro he
    have hh := congrArg (fun p : Schoenflies.Plane => p 0) he
    norm_num [Schoenflies.cornerNE,Schoenflies.cornerSW,Schoenflies.Plane.mk] at hh
  obtain ⟨_e,F,_hF,hFC,hFa,hFb⟩ := exists_two_marked_plane_homeomorph
    j k hj hk Schoenflies.cornerNE Schoenflies.cornerSW a b hne hsw hns ha hb hab
  let η : Path a b :=
    { toFun := fun t => F (modelDiagonal t)
      continuous_toFun := F.continuous.comp modelDiagonal.continuous
      source' := by simpa only [modelDiagonal.source] using hFa
      target' := by simpa only [modelDiagonal.target] using hFb }
  have hη : IsClosedEmbedding η := by
    have hi : Function.Injective η := F.injective.comp modelDiagonal_embedded.injective
    exact IsClosedEmbedding.of_continuous_injective_isClosedMap
      η.continuous hi η.continuous.isClosedMap
  have hin : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 →
      η t ∈ Schoenflies.inside (range k) := by
    intro t ht₀ ht₁
    have hm : F (modelDiagonal t) ∈ F '' Schoenflies.inside Schoenflies.modelCurve :=
      ⟨modelDiagonal t,modelDiagonal_inside t ht₀ ht₁,rfl⟩
    rw [DifferentialGeometry.Topology.PlanarJordan.image_inside,← hr,hFC] at hm
    exact hm
  have harc : Schoenflies.IsArcBetween (range η) a b := by
    simpa only [η.source,η.target] using
      Schoenflies.isArcBetween_range_of_isEmbedding hη.isEmbedding
  have hdiff : range η \ {a,b} ⊆ Schoenflies.inside (range k) := by
    rintro x ⟨⟨t,rfl⟩,hn⟩
    exact hin t
      (fun ht => hn (Or.inl ((congrArg η ht).trans η.source)))
      (fun ht => hn (Or.inr ((congrArg η ht).trans η.target)))
  exact ⟨η,hη,hin,
    DifferentialGeometry.Topology.PlanarJordan.arc_inter_curve_eq_pair harc ha hb hdiff⟩

/-! Reference cells have their actual planar bounded Jordan inside. -/

structure PlanarCell where
  circle : C(loopCircle,Schoenflies.Plane)
  embedded : IsClosedEmbedding circle

namespace PlanarCell

def boundary (Q : PlanarCell) : Set Schoenflies.Plane := range Q.circle
def inside (Q : PlanarCell) : Set Schoenflies.Plane := Schoenflies.inside Q.boundary
def closed (Q : PlanarCell) : Set Schoenflies.Plane := closure Q.inside

theorem jordan (Q : PlanarCell) : Schoenflies.IsJordanCurve Q.boundary :=
  DifferentialGeometry.Topology.PlanarJordan.isJordanCurve_range_of_isEmbedding_addCircle
    (by norm_num : (1 : ℝ) ≠ 0) Q.embedded.isEmbedding

theorem inside_open (Q : PlanarCell) : IsOpen Q.inside :=
  (Schoenflies.jordan_curve_theorem Q.jordan).isOpen_inside

theorem inside_frontier (Q : PlanarCell) : frontier Q.inside = Q.boundary :=
  (Schoenflies.jordan_curve_theorem Q.jordan).frontier_inside

theorem closed_isClosed (Q : PlanarCell) : IsClosed Q.closed := isClosed_closure

theorem closed_isCompact (Q : PlanarCell) : IsCompact Q.closed :=
  (Schoenflies.jordan_curve_theorem Q.jordan).isBounded_inside.isCompact_closure

theorem closed_nonempty (Q : PlanarCell) : Q.closed.Nonempty :=
  (Schoenflies.jordan_curve_theorem Q.jordan).isConnected_inside.nonempty.mono subset_closure

theorem boundary_isCompact (Q : PlanarCell) : IsCompact Q.boundary :=
  isCompact_range Q.circle.continuous

theorem boundary_subset_closed (Q : PlanarCell) : Q.boundary ⊆ Q.closed := by
  rw [← Q.inside_frontier]
  exact frontier_subset_closure

theorem closed_eq_inside_union_boundary (Q : PlanarCell) :
    Q.closed = Q.inside ∪ Q.boundary := by
  exact (Schoenflies.IsRegionOf.inside Q.boundary).closure_eq
    (Schoenflies.jordan_curve_theorem Q.jordan)

theorem open_disjoint_closed (Q R : PlanarCell) (hd : Disjoint Q.inside R.inside) :
    Disjoint Q.inside R.closed := by
  have hh : R.closed ⊆ Q.insideᶜ := closure_minimal
    (fun z hz hi => disjoint_left.mp hd hi hz) Q.inside_open.isClosed_compl
  exact disjoint_left.mpr (fun z hi hc => hh hc hi)

theorem closed_inter_eq_boundary_inter (Q R : PlanarCell)
    (hd : Disjoint Q.inside R.inside) :
    Q.closed ∩ R.closed = Q.boundary ∩ R.boundary := by
  apply Subset.antisymm
  · rintro z ⟨hzQ,hzR⟩
    have hnQ : z ∉ Q.inside := fun hi =>
      disjoint_left.mp (open_disjoint_closed Q R hd) hi hzR
    have hnR : z ∉ R.inside := fun hi =>
      disjoint_left.mp (open_disjoint_closed R Q hd.symm) hi hzQ
    exact ⟨(Q.closed_eq_inside_union_boundary.subset hzQ).resolve_left hnQ,
      (R.closed_eq_inside_union_boundary.subset hzR).resolve_left hnR⟩
  · exact inter_subset_inter Q.boundary_subset_closed R.boundary_subset_closed

/-- Parametrize a supplied reference boundary using only the original
actual circle and its supplied WHOLE boundary correspondence.  This is
boundary data, not a chart on either closed domain. -/
def ofBoundaryMap (P : Cell) (C : Set Schoenflies.Plane)
    (e : ↥(range P.circle) ≃ₜ ↥C) : PlanarCell where
  circle :=
    { toFun := fun t => (e ⟨P.circle t,mem_range_self t⟩ : Schoenflies.Plane)
      continuous_toFun := continuous_subtype_val.comp
        (e.continuous.comp (P.circle.continuous.subtype_mk (fun t => mem_range_self t))) }
  embedded := by
    have hi : Function.Injective (fun t =>
        (e ⟨P.circle t,mem_range_self t⟩ : Schoenflies.Plane)) := by
      intro s t he
      exact P.embedded.injective (congrArg Subtype.val (e.injective (Subtype.ext he)))
    have hc : Continuous (fun t =>
        (e ⟨P.circle t,mem_range_self t⟩ : Schoenflies.Plane)) :=
      continuous_subtype_val.comp
        (e.continuous.comp (P.circle.continuous.subtype_mk (fun t => mem_range_self t)))
    exact IsClosedEmbedding.of_continuous_injective_isClosedMap hc hi hc.isClosedMap

theorem ofBoundaryMap_boundary (P : Cell) (C : Set Schoenflies.Plane)
    (e : ↥(range P.circle) ≃ₜ ↥C) : (ofBoundaryMap P C e).boundary = C := by
  apply Subset.antisymm
  · rintro z ⟨t,rfl⟩
    exact (e ⟨P.circle t,mem_range_self t⟩).property
  · intro z hz
    obtain ⟨x,hx⟩ := e.surjective ⟨z,hz⟩
    obtain ⟨t,ht⟩ := x.property
    refine ⟨t,?_⟩
    have he : (⟨P.circle t,mem_range_self t⟩ : ↥(range P.circle)) = x := Subtype.ext ht
    exact congrArg Subtype.val ((congrArg e he).trans hx)

def boundaryMap (P : Cell) (C : Set Schoenflies.Plane)
    (e : ↥(range P.circle) ≃ₜ ↥C) :
    ↥(range P.circle) ≃ₜ ↥(ofBoundaryMap P C e).boundary :=
  e.trans (Homeomorph.setCongr (ofBoundaryMap_boundary P C e).symm)

theorem ofBoundaryMap_closed (P : Cell) (C : Set Schoenflies.Plane)
    (e : ↥(range P.circle) ≃ₜ ↥C) :
    (ofBoundaryMap P C e).closed = closure (Schoenflies.inside C) := by
  unfold closed inside
  rw [ofBoundaryMap_boundary]

end PlanarCell

/-- The actual planar two-child geometry, not a supplied finite cover. -/
structure PlanarSplit (Q : PlanarCell) where
  left : PlanarCell
  right : PlanarCell
  cut : Set Schoenflies.Plane
  left_in : left.inside ⊆ Q.inside
  right_in : right.inside ⊆ Q.inside
  child_disjoint : Disjoint left.inside right.inside
  closure_union : left.closed ∪ right.closed = Q.closed
  closure_meet : left.closed ∩ right.closed = cut
  circle_union : left.boundary ∪ right.boundary = Q.boundary ∪ cut
  circle_meet : left.boundary ∩ right.boundary = cut

/-! Whole-subset restrictions and recognition inside a larger skeleton. -/

section SubsetMaps
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {G : Set X} {G' : Set Y}

/-- Restrict a whole homeomorphism when membership of the complete two
subsets is equivalent.  The ambient values remain literally the same. -/
def restrictHomeomorph (H : ↥G ≃ₜ ↥G') (A : Set X) (B : Set Y)
    (hAG : A ⊆ G) (hBG : B ⊆ G')
    (hm : ∀ x : ↥G, (x : X) ∈ A ↔ (H x : Y) ∈ B) : ↥A ≃ₜ ↥B where
  toFun x := ⟨(H (Set.inclusion hAG x) : Y),(hm _).mp x.property⟩
  invFun y := ⟨(H.symm (Set.inclusion hBG y) : X),
    (hm _).mpr (by simpa only [H.apply_symm_apply] using y.property)⟩
  left_inv x := by
    apply Subtype.ext
    change (H.symm _ : X) = (x : X)
    rw [show (Set.inclusion hBG
      ⟨(H (Set.inclusion hAG x) : Y),(hm _).mp x.property⟩ : ↥G') =
      H (Set.inclusion hAG x) from rfl,H.symm_apply_apply]
  right_inv y := by
    apply Subtype.ext
    change (H _ : Y) = (y : Y)
    rw [show (Set.inclusion hAG
      ⟨(H.symm (Set.inclusion hBG y) : X),
        (hm _).mpr (by simpa only [H.apply_symm_apply] using y.property)⟩ : ↥G) =
      H.symm (Set.inclusion hBG y) from rfl,H.apply_symm_apply]
  continuous_toFun := ((continuous_subtype_val.comp H.continuous).comp
    (continuous_inclusion hAG)).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.comp H.symm.continuous).comp
    (continuous_inclusion hBG)).subtype_mk _

theorem restrictHomeomorph_apply (H : ↥G ≃ₜ ↥G') (A : Set X) (B : Set Y)
    (hAG : A ⊆ G) (hBG : B ⊆ G')
    (hm : ∀ x : ↥G, (x : X) ∈ A ↔ (H x : Y) ∈ B) (x : ↥A) :
    (restrictHomeomorph H A B hAG hBG hm x : Y) =
      (H (Set.inclusion hAG x) : Y) := rfl

/-- A whole boundary correspondence inside a larger bijective skeleton
also recognizes that whole boundary in the reverse direction. -/
theorem mem_subset_iff_of_whole_agreement
    (H : ↥G ≃ₜ ↥G') (A : Set X) (B : Set Y)
    (hAG : A ⊆ G) (hBG : B ⊆ G') (e : ↥A ≃ₜ ↥B)
    (he : ∀ x : ↥A, (H (Set.inclusion hAG x) : Y) = (e x : Y))
    (x : ↥G) : (x : X) ∈ A ↔ (H x : Y) ∈ B := by
  constructor
  · intro hx
    have he' := he ⟨(x : X),hx⟩
    change (H x : Y) = _ at he'
    exact he'.symm ▸ (e ⟨(x : X),hx⟩).property
  · intro hx
    let a : ↥A := e.symm ⟨(H x : Y),hx⟩
    have ha : (H (Set.inclusion hAG a) : Y) = (H x : Y) := by
      rw [he a]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨(H x : Y),hx⟩)
    have hh : Set.inclusion hAG a = x := H.injective (Subtype.ext ha)
    exact congrArg Subtype.val hh ▸ a.property

end SubsetMaps

theorem mem_iff_of_carrierImage {G : Set BoundarySpace} {G' : Set Schoenflies.Plane}
    (H : ↥G ≃ₜ ↥G') (A : Set BoundarySpace) (B : Set Schoenflies.Plane)
    (hAB : carrierImage H A = B) (x : ↥G) :
    (x : BoundarySpace) ∈ A ↔ (H x : Schoenflies.Plane) ∈ B := by
  rw [← hAB]
  constructor
  · intro hx
    exact ⟨x,hx,rfl⟩
  · rintro ⟨y,hy,he⟩
    have hh : y = x := H.injective (Subtype.ext he)
    exact hh ▸ hy

/-! Structural leaf indices, so every graft has a genuine original parent. -/

abbrev LeafIndex {P : Cell} : Refinement P → Type
  | .leaf _ => PUnit
  | .node _ L R => LeafIndex L ⊕ LeafIndex R

instance leafIndex_fintype {P : Cell} (T : Refinement P) : Fintype (LeafIndex T) := by
  induction T with
  | leaf P => exact inferInstanceAs (Fintype PUnit)
  | node S L R ihL ihR =>
    letI := ihL
    letI := ihR
    exact inferInstanceAs (Fintype (LeafIndex L ⊕ LeafIndex R))

def sourceLeaf {P : Cell} : (T : Refinement P) → LeafIndex T → Cell
  | .leaf P, _ => P
  | .node _ L R, i => Sum.elim (sourceLeaf L) (sourceLeaf R) i

theorem sourceLeaf_mem {P : Cell} (T : Refinement P) :
    ∀ i : LeafIndex T, sourceLeaf T i ∈ T.leaves := by
  induction T with
  | leaf P => intro i; exact List.mem_singleton.mpr rfl
  | node S L R ihL ihR =>
    rintro (i | i)
    · exact List.mem_append.mpr (Or.inl (ihL i))
    · exact List.mem_append.mpr (Or.inr (ihR i))

theorem exists_sourceLeaf_of_mem {P : Cell} (T : Refinement P) :
    ∀ {D : Cell}, D ∈ T.leaves → ∃ i : LeafIndex T, sourceLeaf T i = D := by
  induction T with
  | leaf P =>
    intro D hD
    exact ⟨PUnit.unit,(List.mem_singleton.mp hD).symm⟩
  | node S L R ihL ihR =>
    intro D hD
    rcases List.mem_append.mp hD with hL | hR
    · obtain ⟨i,hi⟩ := ihL hL
      exact ⟨Sum.inl i,hi⟩
    · obtain ⟨i,hi⟩ := ihR hR
      exact ⟨Sum.inr i,hi⟩

theorem sourceLeaf_closed_cover {P : Cell} (T : Refinement P) (z : BoundarySpace) :
    z ∈ P.closed ↔ ∃ i : LeafIndex T, z ∈ (sourceLeaf T i).closed := by
  constructor
  · intro hz
    obtain ⟨D,hD,hzD⟩ := (T.closed_cover z).mp hz
    obtain ⟨i,hi⟩ := exists_sourceLeaf_of_mem T hD
    exact ⟨i,hi.symm ▸ hzD⟩
  · rintro ⟨i,hi⟩
    exact (T.closed_cover z).mpr ⟨sourceLeaf T i,sourceLeaf_mem T i,hi⟩

theorem sourceLeaf_inside_subset {P : Cell} (T : Refinement P) (i : LeafIndex T) :
    (sourceLeaf T i).inside ⊆ P.inside := T.leaf_inside_subset (sourceLeaf_mem T i)

theorem sourceLeaf_circle_subset {P : Cell} (T : Refinement P) (i : LeafIndex T) :
    range (sourceLeaf T i).circle ⊆ T.seams := T.leaf_circle_subset (sourceLeaf_mem T i)

theorem sourceLeaf_closed_subset {P : Cell} (T : Refinement P) (i : LeafIndex T) :
    (sourceLeaf T i).closed ⊆ P.closed := T.leaf_closed_subset (sourceLeaf_mem T i)

theorem sourceLeaf_disjoint {P : Cell} (T : Refinement P) :
    ∀ i j : LeafIndex T, i ≠ j →
      Disjoint (sourceLeaf T i).inside (sourceLeaf T j).inside := by
  induction T with
  | leaf P =>
    intro i j hij
    exact False.elim (hij (Subsingleton.elim i j))
  | node S L R ihL ihR =>
    rintro (i | i) (j | j) hij
    · exact ihL i j (fun he => hij (congrArg Sum.inl he))
    · exact S.child_disjoint.mono
        (sourceLeaf_inside_subset L i) (sourceLeaf_inside_subset R j)
    · exact S.child_disjoint.symm.mono
        (sourceLeaf_inside_subset R i) (sourceLeaf_inside_subset L j)
    · exact ihR i j (fun he => hij (congrArg Sum.inr he))

theorem actual_closed_inter_eq_circle_inter (D E : Cell)
    (hd : Disjoint D.inside E.inside) :
    D.closed ∩ E.closed = range D.circle ∩ range E.circle := by
  apply Subset.antisymm
  · rintro z ⟨hzD,hzE⟩
    have hnD : z ∉ D.inside := fun hi =>
      disjoint_left.mp (R148ClosedSplitGeometry.open_disjoint_closed D E hd) hi hzE
    have hnE : z ∉ E.inside := fun hi =>
      disjoint_left.mp (R148ClosedSplitGeometry.open_disjoint_closed E D hd.symm) hi hzD
    have hfD : z ∈ frontier D.inside :=
      ((closure_eq_self_union_frontier (s := D.inside)).subset hzD).resolve_left hnD
    have hfE : z ∈ frontier E.inside :=
      ((closure_eq_self_union_frontier (s := E.inside)).subset hzE).resolve_left hnE
    exact ⟨D.inside_frontier ▸ hfD,E.inside_frontier ▸ hfE⟩
  · exact inter_subset_inter (R148CellBridges.circle_subset_closed D)
      (R148CellBridges.circle_subset_closed E)

/-! Mirror a genuine actual split, preserving the complete parent map. -/

structure MirroredSplit {P : Cell} (S : BinarySplit P) (Q : PlanarCell)
    (e : ↥(range P.circle) ≃ₜ ↥Q.boundary) where
  target : PlanarSplit Q
  graphHomeomorph : ↥(range P.circle ∪ range S.cut) ≃ₜ ↥(Q.boundary ∪ target.cut)
  parent_agree : ∀ x : ↥(range P.circle),
    (graphHomeomorph (Set.inclusion subset_union_left x) : Schoenflies.Plane) = (e x : _)
  leftBoundary : ↥(range S.left.circle) ≃ₜ ↥target.left.boundary
  rightBoundary : ↥(range S.right.circle) ≃ₜ ↥target.right.boundary
  left_agree : ∀ x : ↥(range S.left.circle),
    (graphHomeomorph (Set.inclusion (split_left_circle_in_graph S) x) : Schoenflies.Plane) =
      (leftBoundary x : _)
  right_agree : ∀ x : ↥(range S.right.circle),
    (graphHomeomorph (Set.inclusion (split_right_circle_in_graph S) x) : Schoenflies.Plane) =
      (rightBoundary x : _)

/-- Neither a reference cut nor a reference child matching is supplied by
the caller: this mirrors every already given actual BinarySplit. -/
theorem exists_mirrored_split {P : Cell} (S : BinarySplit P) (Q : PlanarCell)
    (e : ↥(range P.circle) ≃ₜ ↥Q.boundary) : Nonempty (MirroredSplit S Q e) := by
  let a' : Schoenflies.Plane := (e ⟨S.a,split_a_on_parent S⟩ : _)
  let b' : Schoenflies.Plane := (e ⟨S.b,split_b_on_parent S⟩ : _)
  have ha' : a' ∈ range Q.circle := (e ⟨S.a,split_a_on_parent S⟩).property
  have hb' : b' ∈ range Q.circle := (e ⟨S.b,split_b_on_parent S⟩).property
  have hab' : a' ≠ b' := by
    intro he
    apply S.distinct
    exact congrArg Subtype.val (e.injective (Subtype.ext he))
  obtain ⟨η',hη',hint,_hmeet⟩ :=
    exists_prescribed_planar_crosscut Q.circle Q.embedded a' b' ha' hb' hab'
  obtain ⟨d⟩ := exists_mirrored_crosscut_boundaries P S Q.circle Q.embedded e
    a' b' η' hη' rfl rfl hint
  let R : PlanarSplit Q :=
    { left := ⟨d.leftCircle,d.leftEmbedded⟩
      right := ⟨d.rightCircle,d.rightEmbedded⟩
      cut := range η'
      left_in := d.left_in
      right_in := d.right_in
      child_disjoint := d.child_disjoint
      closure_union := d.closure_union
      closure_meet := d.closure_meet
      circle_union := d.circle_union
      circle_meet := d.circle_meet }
  have hL : R.left.boundary ⊆ Q.boundary ∪ R.cut :=
    subset_union_left.trans R.circle_union.subset
  have hR : R.right.boundary ⊆ Q.boundary ∪ R.cut :=
    subset_union_right.trans R.circle_union.subset
  let eL := restrictHomeomorph d.graphHomeomorph (range S.left.circle) R.left.boundary
    (split_left_circle_in_graph S) hL
    (mem_iff_of_carrierImage d.graphHomeomorph _ _ d.leftImage)
  let eR := restrictHomeomorph d.graphHomeomorph (range S.right.circle) R.right.boundary
    (split_right_circle_in_graph S) hR
    (mem_iff_of_carrierImage d.graphHomeomorph _ _ d.rightImage)
  exact ⟨{
    target := R, graphHomeomorph := d.graphHomeomorph
    parent_agree := fun x => congrArg Subtype.val (d.parent_eq x)
    leftBoundary := eL, rightBoundary := eR
    left_agree := fun _ => rfl, right_agree := fun _ => rfl }⟩

theorem node_seams_eq {P : Cell} (S : BinarySplit P)
    (L : Refinement S.left) (R : Refinement S.right) :
    (Refinement.node S L R).seams = L.seams ∪ R.seams := by
  have hcutL : range S.cut ⊆ L.seams :=
    (S.circle_meet.symm.subset.trans inter_subset_left).trans L.circle_subset_seams
  apply Subset.antisymm
  · rintro z (hz | hz)
    · exact Or.inl (hcutL hz)
    · exact hz
  · exact subset_union_right

theorem child_seams_inter {P : Cell} (S : BinarySplit P)
    (L : Refinement S.left) (R : Refinement S.right) :
    L.seams ∩ R.seams = range S.cut := by
  apply Subset.antisymm
  · exact (inter_subset_inter L.seams_subset_closed R.seams_subset_closed).trans
      S.closure_meet.subset
  · exact S.circle_meet.symm.subset.trans
      (inter_subset_inter L.circle_subset_seams R.circle_subset_seams)

/-! The finite cover is an output of the actual recursive construction. -/

structure FiniteMirroredCover {P : Cell} (T : Refinement P) (Q : PlanarCell)
    (e : ↥(range P.circle) ≃ₜ ↥Q.boundary) where
  referenceLeaf : LeafIndex T → PlanarCell
  skeleton : Set Schoenflies.Plane
  skeleton_compact : IsCompact skeleton
  skeleton_closed_subset : skeleton ⊆ Q.closed
  boundary_subset_skeleton : Q.boundary ⊆ skeleton
  skeletonHomeomorph : ↥T.seams ≃ₜ ↥skeleton
  parent_agree : ∀ x : ↥(range P.circle),
    (skeletonHomeomorph (Set.inclusion T.circle_subset_seams x) : Schoenflies.Plane) =
      (e x : _)
  leafBoundary : ∀ i : LeafIndex T,
    ↥(range (sourceLeaf T i).circle) ≃ₜ ↥(referenceLeaf i).boundary
  leaf_boundary_subset : ∀ i, (referenceLeaf i).boundary ⊆ skeleton
  leaf_agree : ∀ i (x : ↥(range (sourceLeaf T i).circle)),
    (skeletonHomeomorph (Set.inclusion (sourceLeaf_circle_subset T i) x) : Schoenflies.Plane) =
      (leafBoundary i x : _)
  closed_cover : ∀ z : Schoenflies.Plane,
    z ∈ Q.closed ↔ ∃ i : LeafIndex T, z ∈ (referenceLeaf i).closed
  leaf_inside_subset : ∀ i, (referenceLeaf i).inside ⊆ Q.inside
  leaf_disjoint : ∀ i j, i ≠ j →
    Disjoint (referenceLeaf i).inside (referenceLeaf j).inside

namespace FiniteMirroredCover

def leaf (P : Cell) (Q : PlanarCell) (e : ↥(range P.circle) ≃ₜ ↥Q.boundary) :
    FiniteMirroredCover (Refinement.leaf P) Q e where
  referenceLeaf := fun _ => Q
  skeleton := Q.boundary
  skeleton_compact := Q.boundary_isCompact
  skeleton_closed_subset := Q.boundary_subset_closed
  boundary_subset_skeleton := Subset.rfl
  skeletonHomeomorph := e
  parent_agree := fun _ => rfl
  leafBoundary := fun _ => e
  leaf_boundary_subset := fun _ => Subset.rfl
  leaf_agree := fun _ _ => rfl
  closed_cover := fun _ => ⟨fun hz => ⟨PUnit.unit,hz⟩,fun ⟨_,hz⟩ => hz⟩
  leaf_inside_subset := fun _ => Subset.rfl
  leaf_disjoint := fun i j hij => False.elim (hij (Subsingleton.elim i j))

theorem leaf_boundary_mem_iff {P : Cell} {T : Refinement P} {Q : PlanarCell}
    {e : ↥(range P.circle) ≃ₜ ↥Q.boundary} (C : FiniteMirroredCover T Q e)
    (i : LeafIndex T) (x : ↥T.seams) :
    (x : BoundarySpace) ∈ range (sourceLeaf T i).circle ↔
      (C.skeletonHomeomorph x : Schoenflies.Plane) ∈ (C.referenceLeaf i).boundary :=
  mem_subset_iff_of_whole_agreement C.skeletonHomeomorph
    (range (sourceLeaf T i).circle) (C.referenceLeaf i).boundary
    (sourceLeaf_circle_subset T i) (C.leaf_boundary_subset i)
    (C.leafBoundary i) (C.leaf_agree i) x

theorem parent_boundary_mem_iff {P : Cell} {T : Refinement P} {Q : PlanarCell}
    {e : ↥(range P.circle) ≃ₜ ↥Q.boundary} (C : FiniteMirroredCover T Q e)
    (x : ↥T.seams) :
    (x : BoundarySpace) ∈ range P.circle ↔
      (C.skeletonHomeomorph x : Schoenflies.Plane) ∈ Q.boundary :=
  mem_subset_iff_of_whole_agreement C.skeletonHomeomorph (range P.circle) Q.boundary
    T.circle_subset_seams C.boundary_subset_skeleton e C.parent_agree x

theorem reference_child_seams_inter {Q : PlanarCell} (R : PlanarSplit Q)
    {G₀ G₁ : Set Schoenflies.Plane}
    (h₀ : G₀ ⊆ R.left.closed) (h₁ : G₁ ⊆ R.right.closed)
    (hb₀ : R.left.boundary ⊆ G₀) (hb₁ : R.right.boundary ⊆ G₁) :
    G₀ ∩ G₁ = R.cut := by
  apply Subset.antisymm
  · exact (inter_subset_inter h₀ h₁).trans R.closure_meet.subset
  · exact R.circle_meet.symm.subset.trans (inter_subset_inter hb₀ hb₁)

/-- The two recursive skeleton maps have the complete same-point relation
in both directions.  Old shared seams are never replaced by finite marks. -/
theorem node_cross_equality {P : Cell} {S : BinarySplit P}
    {L : Refinement S.left} {R : Refinement S.right} {Q : PlanarCell}
    {e : ↥(range P.circle) ≃ₜ ↥Q.boundary} (M : MirroredSplit S Q e)
    (CL : FiniteMirroredCover L M.target.left M.leftBoundary)
    (CR : FiniteMirroredCover R M.target.right M.rightBoundary)
    (x : ↥L.seams) (y : ↥R.seams) :
    (x : BoundarySpace) = (y : BoundarySpace) ↔
      (CL.skeletonHomeomorph x : Schoenflies.Plane) =
        (CR.skeletonHomeomorph y : Schoenflies.Plane) := by
  constructor
  · intro hxy
    have hxK : (x : BoundarySpace) ∈ range S.cut :=
      (child_seams_inter S L R).subset ⟨x.property,hxy.symm ▸ y.property⟩
    have hyK : (y : BoundarySpace) ∈ range S.cut := hxy ▸ hxK
    have hxL : (x : BoundarySpace) ∈ range S.left.circle :=
      (S.circle_meet.symm.subset hxK).1
    have hyR : (y : BoundarySpace) ∈ range S.right.circle :=
      (S.circle_meet.symm.subset hyK).2
    calc
      (CL.skeletonHomeomorph x : Schoenflies.Plane) =
          (M.leftBoundary ⟨(x : BoundarySpace),hxL⟩ : _) := by
        simpa only [Set.inclusion] using CL.parent_agree ⟨(x : BoundarySpace),hxL⟩
      _ = (M.graphHomeomorph ⟨(x : BoundarySpace),Or.inr hxK⟩ : _) :=
        (M.left_agree ⟨(x : BoundarySpace),hxL⟩).symm
      _ = (M.graphHomeomorph ⟨(y : BoundarySpace),Or.inr hyK⟩ : _) :=
        congrArg (fun z : ↥(range P.circle ∪ range S.cut) =>
          (M.graphHomeomorph z : Schoenflies.Plane)) (Subtype.ext hxy)
      _ = (M.rightBoundary ⟨(y : BoundarySpace),hyR⟩ : _) := by
        simpa only [Set.inclusion] using M.right_agree ⟨(y : BoundarySpace),hyR⟩
      _ = (CR.skeletonHomeomorph y : _) := by
        simpa only [Set.inclusion] using (CR.parent_agree ⟨(y : BoundarySpace),hyR⟩).symm
  · intro hxy
    have hi : CL.skeleton ∩ CR.skeleton = M.target.cut :=
      reference_child_seams_inter M.target CL.skeleton_closed_subset CR.skeleton_closed_subset
        CL.boundary_subset_skeleton CR.boundary_subset_skeleton
    have hxK : (CL.skeletonHomeomorph x : Schoenflies.Plane) ∈ M.target.cut :=
      hi.subset ⟨(CL.skeletonHomeomorph x).property,
        hxy.symm ▸ (CR.skeletonHomeomorph y).property⟩
    have hyK : (CR.skeletonHomeomorph y : Schoenflies.Plane) ∈ M.target.cut := hxy ▸ hxK
    have hxL : (x : BoundarySpace) ∈ range S.left.circle :=
      (CL.parent_boundary_mem_iff x).mpr ((M.target.circle_meet.symm.subset hxK).1)
    have hyR : (y : BoundarySpace) ∈ range S.right.circle :=
      (CR.parent_boundary_mem_iff y).mpr ((M.target.circle_meet.symm.subset hyK).2)
    have hh : (M.graphHomeomorph
        (Set.inclusion (split_left_circle_in_graph S) ⟨(x : BoundarySpace),hxL⟩) :
        Schoenflies.Plane) =
        (M.graphHomeomorph
        (Set.inclusion (split_right_circle_in_graph S) ⟨(y : BoundarySpace),hyR⟩) : _) := by
      rw [M.left_agree,M.right_agree]
      exact (CL.parent_agree ⟨(x : BoundarySpace),hxL⟩).symm.trans
        (hxy.trans (CR.parent_agree ⟨(y : BoundarySpace),hyR⟩))
    exact congrArg Subtype.val (M.graphHomeomorph.injective (Subtype.ext hh))

/-- Paste the two full recursive realizations through the actual shared
crosscut.  Every original parent-circle value and every descendant circle
value is retained. -/
def node {P : Cell} {S : BinarySplit P}
    {L : Refinement S.left} {R : Refinement S.right} {Q : PlanarCell}
    {e : ↥(range P.circle) ≃ₜ ↥Q.boundary} (M : MirroredSplit S Q e)
    (CL : FiniteMirroredCover L M.target.left M.leftBoundary)
    (CR : FiniteMirroredCover R M.target.right M.rightBoundary) :
    FiniteMirroredCover (Refinement.node S L R) Q e := by
  let hg := glue_compact_union_homeomorph L.seams R.seams CL.skeleton CR.skeleton
    L.seams_isCompact R.seams_isCompact CL.skeletonHomeomorph CR.skeletonHomeomorph
    (node_cross_equality M CL CR)
  let G := Classical.choose hg
  have hGL := (Classical.choose_spec hg).1
  have hGR := (Classical.choose_spec hg).2
  let H : ↥(Refinement.node S L R).seams ≃ₜ ↥(CL.skeleton ∪ CR.skeleton) :=
    (Homeomorph.setCongr (node_seams_eq S L R)).trans G
  have hHL (x : ↥L.seams) :
      (H ⟨(x : BoundarySpace),(node_seams_eq S L R).symm.subset (Or.inl x.property)⟩ :
        Schoenflies.Plane) = (CL.skeletonHomeomorph x : _) := by
    change (G (Set.inclusion subset_union_left x) : Schoenflies.Plane) = _
    exact congrArg Subtype.val (hGL x)
  have hHR (x : ↥R.seams) :
      (H ⟨(x : BoundarySpace),(node_seams_eq S L R).symm.subset (Or.inr x.property)⟩ :
        Schoenflies.Plane) = (CR.skeletonHomeomorph x : _) := by
    change (G (Set.inclusion subset_union_right x) : Schoenflies.Plane) = _
    exact congrArg Subtype.val (hGR x)
  refine {
    referenceLeaf := Sum.elim CL.referenceLeaf CR.referenceLeaf
    skeleton := CL.skeleton ∪ CR.skeleton
    skeleton_compact := CL.skeleton_compact.union CR.skeleton_compact
    skeleton_closed_subset := union_subset
      (CL.skeleton_closed_subset.trans (closure_mono M.target.left_in))
      (CR.skeleton_closed_subset.trans (closure_mono M.target.right_in))
    boundary_subset_skeleton := ?_
    skeletonHomeomorph := H
    parent_agree := ?_
    leafBoundary := fun i => Sum.casesOn i CL.leafBoundary CR.leafBoundary
    leaf_boundary_subset := ?_
    leaf_agree := ?_
    closed_cover := ?_
    leaf_inside_subset := ?_
    leaf_disjoint := ?_ }
  · intro z hz
    rcases M.target.circle_union.symm.subset (Or.inl hz) with hzL | hzR
    · exact Or.inl (CL.boundary_subset_skeleton hzL)
    · exact Or.inr (CR.boundary_subset_skeleton hzR)
  · intro x
    rcases S.circle_union.symm.subset (Or.inl x.property) with hxL | hxR
    · exact (hHL ⟨(x : BoundarySpace),L.circle_subset_seams hxL⟩).trans
        ((CL.parent_agree ⟨(x : BoundarySpace),hxL⟩).trans
        ((M.left_agree ⟨(x : BoundarySpace),hxL⟩).symm.trans (M.parent_agree x)))
    · exact (hHR ⟨(x : BoundarySpace),R.circle_subset_seams hxR⟩).trans
        ((CR.parent_agree ⟨(x : BoundarySpace),hxR⟩).trans
        ((M.right_agree ⟨(x : BoundarySpace),hxR⟩).symm.trans (M.parent_agree x)))
  · rintro (i | i)
    · exact (CL.leaf_boundary_subset i).trans subset_union_left
    · exact (CR.leaf_boundary_subset i).trans subset_union_right
  · rintro (i | i) x
    · exact (hHL (Set.inclusion (sourceLeaf_circle_subset L i) x)).trans (CL.leaf_agree i x)
    · exact (hHR (Set.inclusion (sourceLeaf_circle_subset R i) x)).trans (CR.leaf_agree i x)
  · intro z
    rw [← M.target.closure_union]
    constructor
    · rintro (hz | hz)
      · obtain ⟨i,hi⟩ := (CL.closed_cover z).mp hz
        exact ⟨Sum.inl i,hi⟩
      · obtain ⟨i,hi⟩ := (CR.closed_cover z).mp hz
        exact ⟨Sum.inr i,hi⟩
    · rintro ⟨i,hi⟩
      rcases i with i | i
      · exact Or.inl ((CL.closed_cover z).mpr ⟨i,hi⟩)
      · exact Or.inr ((CR.closed_cover z).mpr ⟨i,hi⟩)
  · rintro (i | i)
    · exact (CL.leaf_inside_subset i).trans M.target.left_in
    · exact (CR.leaf_inside_subset i).trans M.target.right_in
  · rintro (i | i) (j | j) hij
    · exact CL.leaf_disjoint i j (fun he => hij (congrArg Sum.inl he))
    · exact M.target.child_disjoint.mono (CL.leaf_inside_subset i) (CR.leaf_inside_subset j)
    · exact M.target.child_disjoint.symm.mono (CR.leaf_inside_subset i) (CL.leaf_inside_subset j)
    · exact CR.leaf_disjoint i j (fun he => hij (congrArg Sum.inr he))

theorem leaf_closed_subset {P : Cell} {T : Refinement P} {Q : PlanarCell}
    {e : ↥(range P.circle) ≃ₜ ↥Q.boundary} (C : FiniteMirroredCover T Q e)
    (i : LeafIndex T) : (C.referenceLeaf i).closed ⊆ Q.closed :=
  closure_mono (C.leaf_inside_subset i)

theorem node_left_agree {P : Cell} {S : BinarySplit P}
    {L : Refinement S.left} {R : Refinement S.right} {Q : PlanarCell}
    {e : ↥(range P.circle) ≃ₜ ↥Q.boundary} (M : MirroredSplit S Q e)
    (CL : FiniteMirroredCover L M.target.left M.leftBoundary)
    (CR : FiniteMirroredCover R M.target.right M.rightBoundary) (x : ↥L.seams) :
    ((node M CL CR).skeletonHomeomorph
      ⟨(x : BoundarySpace),(node_seams_eq S L R).symm.subset (Or.inl x.property)⟩ :
      Schoenflies.Plane) = (CL.skeletonHomeomorph x : _) := by
  change (Classical.choose (glue_compact_union_homeomorph
    L.seams R.seams CL.skeleton CR.skeleton L.seams_isCompact R.seams_isCompact
    CL.skeletonHomeomorph CR.skeletonHomeomorph (node_cross_equality M CL CR))
    (Set.inclusion subset_union_left x) : Schoenflies.Plane) = _
  exact congrArg Subtype.val ((Classical.choose_spec (glue_compact_union_homeomorph
    L.seams R.seams CL.skeleton CR.skeleton L.seams_isCompact R.seams_isCompact
    CL.skeletonHomeomorph CR.skeletonHomeomorph (node_cross_equality M CL CR))).1 x)

theorem node_right_agree {P : Cell} {S : BinarySplit P}
    {L : Refinement S.left} {R : Refinement S.right} {Q : PlanarCell}
    {e : ↥(range P.circle) ≃ₜ ↥Q.boundary} (M : MirroredSplit S Q e)
    (CL : FiniteMirroredCover L M.target.left M.leftBoundary)
    (CR : FiniteMirroredCover R M.target.right M.rightBoundary) (x : ↥R.seams) :
    ((node M CL CR).skeletonHomeomorph
      ⟨(x : BoundarySpace),(node_seams_eq S L R).symm.subset (Or.inr x.property)⟩ :
      Schoenflies.Plane) = (CR.skeletonHomeomorph x : _) := by
  change (Classical.choose (glue_compact_union_homeomorph
    L.seams R.seams CL.skeleton CR.skeleton L.seams_isCompact R.seams_isCompact
    CL.skeletonHomeomorph CR.skeletonHomeomorph (node_cross_equality M CL CR))
    (Set.inclusion subset_union_right x) : Schoenflies.Plane) = _
  exact congrArg Subtype.val ((Classical.choose_spec (glue_compact_union_homeomorph
    L.seams R.seams CL.skeleton CR.skeleton L.seams_isCompact R.seams_isCompact
    CL.skeletonHomeomorph CR.skeletonHomeomorph (node_cross_equality M CL CR))).2 x)

/-- The skeleton homeomorphism carries the complete boundary intersection
of any two leaves to the complete reference boundary intersection. -/
theorem whole_boundary_inter_image {P : Cell} {T : Refinement P} {Q : PlanarCell}
    {e : ↥(range P.circle) ≃ₜ ↥Q.boundary} (C : FiniteMirroredCover T Q e)
    (i j : LeafIndex T) :
    carrierImage C.skeletonHomeomorph
      (range (sourceLeaf T i).circle ∩ range (sourceLeaf T j).circle) =
      (C.referenceLeaf i).boundary ∩ (C.referenceLeaf j).boundary := by
  apply Subset.antisymm
  · rintro z ⟨x,⟨hxi,hxj⟩,rfl⟩
    exact ⟨(C.leaf_boundary_mem_iff i x).mp hxi,(C.leaf_boundary_mem_iff j x).mp hxj⟩
  · rintro z ⟨hzi,hzj⟩
    let y : ↥C.skeleton := ⟨z,C.leaf_boundary_subset i hzi⟩
    let x := C.skeletonHomeomorph.symm y
    have hi : (x : BoundarySpace) ∈ range (sourceLeaf T i).circle :=
      (C.leaf_boundary_mem_iff i x).mpr (by simpa only [x,C.skeletonHomeomorph.apply_symm_apply] using hzi)
    have hj : (x : BoundarySpace) ∈ range (sourceLeaf T j).circle :=
      (C.leaf_boundary_mem_iff j x).mpr (by simpa only [x,C.skeletonHomeomorph.apply_symm_apply] using hzj)
    exact ⟨x,⟨hi,hj⟩,congrArg Subtype.val (C.skeletonHomeomorph.apply_symm_apply y)⟩

/-- Every off-diagonal full closed-leaf intersection, including all shared
old seams, is carried exactly.  No map on either leaf interior is needed. -/
theorem whole_closed_inter_image {P : Cell} {T : Refinement P} {Q : PlanarCell}
    {e : ↥(range P.circle) ≃ₜ ↥Q.boundary} (C : FiniteMirroredCover T Q e)
    (i j : LeafIndex T) (hij : i ≠ j) :
    carrierImage C.skeletonHomeomorph
      ((sourceLeaf T i).closed ∩ (sourceLeaf T j).closed) =
      (C.referenceLeaf i).closed ∩ (C.referenceLeaf j).closed := by
  rw [actual_closed_inter_eq_circle_inter _ _ (sourceLeaf_disjoint T i j hij),
    PlanarCell.closed_inter_eq_boundary_inter _ _ (C.leaf_disjoint i j hij)]
  exact C.whole_boundary_inter_image i j

/-- The two directions of WHOLE closed-cell incidence are derived from the
constructed skeleton and genuine disjoint-inside geometry. -/
theorem incidence_iff {P : Cell} {T : Refinement P} {Q : PlanarCell}
    {e : ↥(range P.circle) ≃ₜ ↥Q.boundary} (C : FiniteMirroredCover T Q e)
    (i j : LeafIndex T) :
    ((sourceLeaf T i).closed ∩ (sourceLeaf T j).closed).Nonempty ↔
      ((C.referenceLeaf i).closed ∩ (C.referenceLeaf j).closed).Nonempty := by
  by_cases hij : i = j
  · subst j
    simp only [inter_self]
    exact ⟨fun _ => (C.referenceLeaf i).closed_nonempty,
      fun _ => (sourceLeaf T i).closed_nonempty⟩
  · rw [← C.whole_closed_inter_image i j hij]
    constructor
    · rintro ⟨x,hxi,hxj⟩
      have hxS : x ∈ T.seams := sourceLeaf_circle_subset T i
        ((actual_closed_inter_eq_circle_inter _ _ (sourceLeaf_disjoint T i j hij)).subset
          ⟨hxi,hxj⟩).1
      exact ⟨(C.skeletonHomeomorph ⟨x,hxS⟩ : Schoenflies.Plane),
        ⟨⟨x,hxS⟩,⟨hxi,hxj⟩,rfl⟩⟩
    · rintro ⟨z,x,hx,hxz⟩
      exact ⟨(x : BoundarySpace),hx⟩

end FiniteMirroredCover

/-- Unconditional finite mirroring from only the whole original boundary
map.  All reference cells, the full cover, and both incidence directions
are outputs.  This does not include a shrinking reference mesh. -/
theorem exists_finite_mirrored_cover {P : Cell} (T : Refinement P) :
    ∀ (Q : PlanarCell) (e : ↥(range P.circle) ≃ₜ ↥Q.boundary),
      Nonempty (FiniteMirroredCover T Q e) := by
  induction T with
  | leaf P => intro Q e; exact ⟨FiniteMirroredCover.leaf P Q e⟩
  | node S L R ihL ihR =>
    intro Q e
    obtain ⟨M⟩ := exists_mirrored_split S Q e
    obtain ⟨CL⟩ := ihL M.target.left M.leftBoundary
    obtain ⟨CR⟩ := ihR M.target.right M.rightBoundary
    exact ⟨FiniteMirroredCover.node M CL CR⟩

/-- No parametrization of the reference mother is a caller input: the
given whole original boundary map constructs it.  In particular this
applies to any genuine planar Jordan mother and its given correspondence. -/
theorem exists_finite_mirrored_cover_from_boundary {P : Cell} (T : Refinement P)
    (C : Set Schoenflies.Plane) (e : ↥(range P.circle) ≃ₜ ↥C) :
    Nonempty (FiniteMirroredCover T (PlanarCell.ofBoundaryMap P C e)
      (PlanarCell.boundaryMap P C e)) :=
  exists_finite_mirrored_cover T _ _

theorem original_boundary_agree {P : Cell} {T : Refinement P}
    {C : Set Schoenflies.Plane} {e : ↥(range P.circle) ≃ₜ ↥C}
    (M : FiniteMirroredCover T (PlanarCell.ofBoundaryMap P C e)
      (PlanarCell.boundaryMap P C e)) (x : ↥(range P.circle)) :
    (M.skeletonHomeomorph (Set.inclusion T.circle_subset_seams x) : Schoenflies.Plane) =
      (e x : _) := M.parent_agree x

/-! Preserve the constructed reference splits when the actual tree grafts. -/

/-- Remember each derived one-split realization.  This retains the old
reference geometry under later grafts rather than choosing it again. -/
inductive MirroredTree : {P : Cell} → (T : Refinement P) → (Q : PlanarCell) →
    (↥(range P.circle) ≃ₜ ↥Q.boundary) → Type
  | leaf (P : Cell) (Q : PlanarCell) (e : ↥(range P.circle) ≃ₜ ↥Q.boundary) :
      MirroredTree (Refinement.leaf P) Q e
  | node {P : Cell} {S : BinarySplit P}
      {L : Refinement S.left} {R : Refinement S.right} {Q : PlanarCell}
      {e : ↥(range P.circle) ≃ₜ ↥Q.boundary} (M : MirroredSplit S Q e)
      (left : MirroredTree L M.target.left M.leftBoundary)
      (right : MirroredTree R M.target.right M.rightBoundary) :
      MirroredTree (Refinement.node S L R) Q e

namespace MirroredTree

def toCover : {P : Cell} → {T : Refinement P} → {Q : PlanarCell} →
    {e : ↥(range P.circle) ≃ₜ ↥Q.boundary} →
    MirroredTree T Q e → FiniteMirroredCover T Q e
  | _,_,_,_,.leaf P Q e => FiniteMirroredCover.leaf P Q e
  | _,_,_,_,.node M left right => FiniteMirroredCover.node M left.toCover right.toCover

end MirroredTree

theorem exists_mirrored_tree {P : Cell} (T : Refinement P) :
    ∀ (Q : PlanarCell) (e : ↥(range P.circle) ≃ₜ ↥Q.boundary),
      Nonempty (MirroredTree T Q e) := by
  induction T with
  | leaf P => intro Q e; exact ⟨MirroredTree.leaf P Q e⟩
  | node S L R ihL ihR =>
    intro Q e
    obtain ⟨M⟩ := exists_mirrored_split S Q e
    obtain ⟨ML⟩ := ihL M.target.left M.leftBoundary
    obtain ⟨MR⟩ := ihR M.target.right M.rightBoundary
    exact ⟨MirroredTree.node M ML MR⟩

/-- Each new structural leaf remembers its genuine old actual leaf. -/
def graftParentIndex {P : Cell} : (T : Refinement P) → (f : ∀ D : Cell, Refinement D) →
    LeafIndex (T.graft f) → LeafIndex T
  | .leaf _,_,_ => PUnit.unit
  | .node _ L R,f,i => Sum.elim
      (fun j => Sum.inl (graftParentIndex L f j))
      (fun j => Sum.inr (graftParentIndex R f j)) i

theorem graft_actual_parent_closed_subset {P : Cell} (T : Refinement P)
    (f : ∀ D : Cell, Refinement D) : ∀ i : LeafIndex (T.graft f),
    (sourceLeaf (T.graft f) i).closed ⊆ (sourceLeaf T (graftParentIndex T f i)).closed := by
  induction T with
  | leaf P =>
    intro i
    simpa only [Refinement.graft, graftParentIndex, sourceLeaf] using
      sourceLeaf_closed_subset (f P) i
  | node S L R ihL ihR =>
    rintro (i | i)
    · exact ihL i
    · exact ihR i

namespace MirroredTree

/-- Graft only inside the already constructed reference leaves.  Existing
reference splits and their entire old graph correspondences are retained. -/
def graft : {P : Cell} → {T : Refinement P} → {Q : PlanarCell} →
    {e : ↥(range P.circle) ≃ₜ ↥Q.boundary} → (M : MirroredTree T Q e) →
    (f : ∀ D : Cell, Refinement D) → MirroredTree (T.graft f) Q e
  | _,_,_,_,.leaf P Q e,f => Classical.choice (exists_mirrored_tree (f P) Q e)
  | _,_,_,_,.node M left right,f => .node M (left.graft f) (right.graft f)

theorem skeleton_subset_graft {P : Cell} {T : Refinement P} {Q : PlanarCell}
    {e : ↥(range P.circle) ≃ₜ ↥Q.boundary} (M : MirroredTree T Q e)
    (f : ∀ D : Cell, Refinement D) :
    M.toCover.skeleton ⊆ (M.graft f).toCover.skeleton := by
  induction M with
  | leaf P Q e =>
    simpa only [toCover, FiniteMirroredCover.leaf] using
      (graft (.leaf P Q e) f).toCover.boundary_subset_skeleton
  | node M ML MR ihL ihR => exact union_subset_union ihL ihR

/-- Every old actual seam value agrees literally with its new value. -/
theorem whole_seams_graft_agree {P : Cell} {T : Refinement P} {Q : PlanarCell}
    {e : ↥(range P.circle) ≃ₜ ↥Q.boundary} (M : MirroredTree T Q e)
    (f : ∀ D : Cell, Refinement D) : ∀ x : ↥T.seams,
    ((M.graft f).toCover.skeletonHomeomorph (Set.inclusion (T.seams_subset_graft f) x) :
      Schoenflies.Plane) = (M.toCover.skeletonHomeomorph x : _) := by
  induction M with
  | leaf P Q e =>
    intro x
    simpa only [toCover, FiniteMirroredCover.leaf, Set.inclusion, Refinement.seams] using
      (graft (.leaf P Q e) f).toCover.parent_agree x
  | @node P S L R Q e M ML MR ihL ihR =>
    intro x
    rcases (node_seams_eq S L R).subset x.property with hxL | hxR
    · let xL : ↥L.seams := ⟨(x : BoundarySpace),hxL⟩
      exact (FiniteMirroredCover.node_left_agree M (ML.graft f).toCover (MR.graft f).toCover
        (Set.inclusion (L.seams_subset_graft f) xL)).trans
        ((ihL xL).trans (FiniteMirroredCover.node_left_agree M ML.toCover MR.toCover xL).symm)
    · let xR : ↥R.seams := ⟨(x : BoundarySpace),hxR⟩
      exact (FiniteMirroredCover.node_right_agree M (ML.graft f).toCover (MR.graft f).toCover
        (Set.inclusion (R.seams_subset_graft f) xR)).trans
        ((ihR xR).trans (FiniteMirroredCover.node_right_agree M ML.toCover MR.toCover xR).symm)

/-- The reference child follows exactly the same structural old parent as
the actual child; neither side chooses an unrelated containing cell. -/
theorem graft_reference_parent_closed_subset {P : Cell} {T : Refinement P} {Q : PlanarCell}
    {e : ↥(range P.circle) ≃ₜ ↥Q.boundary} (M : MirroredTree T Q e)
    (f : ∀ D : Cell, Refinement D) : ∀ i : LeafIndex (T.graft f),
    ((M.graft f).toCover.referenceLeaf i).closed ⊆
      (M.toCover.referenceLeaf (graftParentIndex T f i)).closed := by
  induction M with
  | leaf P Q e =>
    intro i
    simpa only [toCover, FiniteMirroredCover.leaf] using
      (graft (.leaf P Q e) f).toCover.leaf_closed_subset i
  | node M ML MR ihL ihR =>
    rintro (i | i)
    · simpa only [graft, toCover, FiniteMirroredCover.node, graftParentIndex, Sum.elim] using ihL i
    · simpa only [graft, toCover, FiniteMirroredCover.node, graftParentIndex, Sum.elim] using ihR i

/-- One graft has all the compatibility properties needed to iterate a
finite mirrored realization.  Reference mesh control is a separate input
for the future alternating construction, not asserted here. -/
theorem graft_compatible {P : Cell} {T : Refinement P} {Q : PlanarCell}
    {e : ↥(range P.circle) ≃ₜ ↥Q.boundary} (M : MirroredTree T Q e)
    (f : ∀ D : Cell, Refinement D) :
    M.toCover.skeleton ⊆ (M.graft f).toCover.skeleton ∧
    (∀ x : ↥T.seams,
      ((M.graft f).toCover.skeletonHomeomorph (Set.inclusion (T.seams_subset_graft f) x) :
        Schoenflies.Plane) = (M.toCover.skeletonHomeomorph x : _)) ∧
    (∀ i : LeafIndex (T.graft f),
      (sourceLeaf (T.graft f) i).closed ⊆
        (sourceLeaf T (graftParentIndex T f i)).closed ∧
      ((M.graft f).toCover.referenceLeaf i).closed ⊆
        (M.toCover.referenceLeaf (graftParentIndex T f i)).closed) :=
  ⟨M.skeleton_subset_graft f,M.whole_seams_graft_agree f,
    fun i => ⟨graft_actual_parent_closed_subset T f i,
      M.graft_reference_parent_closed_subset f i⟩⟩

end MirroredTree

end RauzyN4.R148FiniteMirroredCellCovers
