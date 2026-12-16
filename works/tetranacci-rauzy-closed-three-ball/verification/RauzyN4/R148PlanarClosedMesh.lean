import RauzyN4.R148FiniteMirroredCellCovers
import DifferentialGeometry.Topology.PlanarJordan.StripExtension
import DifferentialGeometry.External.Schoenflies.LocalGrid
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
Finite genuine planar crosscut meshes.  Every node stores a whole embedded
crosscut, and every size assertion concerns the complete closed leaf.
The planar relative Schoenflies theorem is used only between genuine planar
Jordan curves.  No abstract BoundarySpace disk identification is asserted.
-/

noncomputable section
open Set Topology
open DifferentialGeometry.Topology

namespace RauzyN4.R148PlanarClosedMesh
open R148FiniteMirroredCellCovers
open DifferentialGeometry.Topology.PlanarJordan

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8000

abbrev Plane := Schoenflies.Plane

/-- In addition to the whole region partition, a planar node retains the
actual endpoint-parametrized crosscut needed for reverse mirroring. -/
structure PlanarCutSplit (Q : PlanarCell) extends PlanarSplit Q where
  a : Plane
  b : Plane
  distinct : a ≠ b
  path : Path a b
  embedded : IsClosedEmbedding path
  carrier_in : range path ⊆ Q.closed
  interior_in : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → path t ∈ Q.inside
  parent_meet : range path ∩ Q.boundary = {a,b}
  cut_eq : toPlanarSplit.cut = range path

inductive PlanarRefinement : PlanarCell → Type
  | leaf (Q : PlanarCell) : PlanarRefinement Q
  | node {Q : PlanarCell} (S : PlanarCutSplit Q)
      (L : PlanarRefinement S.left) (R : PlanarRefinement S.right) : PlanarRefinement Q

namespace PlanarRefinement

def leaves {Q : PlanarCell} : PlanarRefinement Q → List PlanarCell
  | .leaf Q => [Q]
  | .node _ L R => L.leaves ++ R.leaves

def seams {Q : PlanarCell} : PlanarRefinement Q → Set Plane
  | .leaf Q => Q.boundary
  | .node S L R => S.cut ∪ (L.seams ∪ R.seams)

theorem leaf_inside_subset {Q : PlanarCell} (T : PlanarRefinement Q)
    {E : PlanarCell} (hE : E ∈ T.leaves) : E.inside ⊆ Q.inside := by
  induction T with
  | leaf Q =>
    have he : E = Q := List.mem_singleton.mp hE
    subst E
    exact Subset.rfl
  | node S L R ihL ihR =>
    rcases List.mem_append.mp hE with hl | hr
    · exact (ihL hl).trans S.left_in
    · exact (ihR hr).trans S.right_in

theorem leaf_closed_subset {Q : PlanarCell} (T : PlanarRefinement Q)
    {E : PlanarCell} (hE : E ∈ T.leaves) : E.closed ⊆ Q.closed :=
  closure_mono (T.leaf_inside_subset hE)

theorem closed_cover {Q : PlanarCell} (T : PlanarRefinement Q) (z : Plane) :
    z ∈ Q.closed ↔ ∃ E ∈ T.leaves, z ∈ E.closed := by
  induction T with
  | leaf Q => simp only [leaves,List.mem_singleton,exists_eq_left]
  | node S L R ihL ihR =>
    rw [← S.closure_union]
    change (z ∈ S.left.closed ∨ z ∈ S.right.closed) ↔ _
    rw [ihL,ihR]
    simp only [leaves,List.mem_append,or_and_right,exists_or]

theorem leaves_pairwise {Q : PlanarCell} (T : PlanarRefinement Q) :
    T.leaves.Pairwise (fun E F => Disjoint E.inside F.inside) := by
  induction T with
  | leaf Q => simp [leaves]
  | node S L R ihL ihR =>
    exact List.pairwise_append.mpr ⟨ihL,ihR,fun E he F hf =>
      S.child_disjoint.mono (L.leaf_inside_subset he) (R.leaf_inside_subset hf)⟩

theorem boundary_subset_seams {Q : PlanarCell} (T : PlanarRefinement Q) :
    Q.boundary ⊆ T.seams := by
  induction T with
  | leaf Q => exact Subset.rfl
  | node S L R ihL ihR =>
    intro z hz
    rcases S.circle_union.symm.subset (Or.inl hz) with hl | hr
    · exact Or.inr (Or.inl (ihL hl))
    · exact Or.inr (Or.inr (ihR hr))

theorem seams_subset_closed {Q : PlanarCell} (T : PlanarRefinement Q) :
    T.seams ⊆ Q.closed := by
  induction T with
  | leaf Q => exact Q.boundary_subset_closed
  | node S L R ihL ihR =>
    have hc := S.carrier_in
    rw [← S.cut_eq] at hc
    exact union_subset hc (union_subset
      (ihL.trans (closure_mono S.left_in)) (ihR.trans (closure_mono S.right_in)))

theorem seams_isCompact {Q : PlanarCell} (T : PlanarRefinement Q) :
    IsCompact T.seams := by
  induction T with
  | leaf Q => exact Q.boundary_isCompact
  | node S L R ihL ihR =>
    have hc : IsCompact S.cut := S.cut_eq.symm ▸ isCompact_range S.path.continuous
    exact hc.union (ihL.union ihR)

def graft {Q : PlanarCell} (T : PlanarRefinement Q)
    (f : ∀ E : PlanarCell, PlanarRefinement E) : PlanarRefinement Q :=
  match T with
  | .leaf Q => f Q
  | .node S L R => .node S (L.graft f) (R.graft f)

theorem graft_leaf_origin {Q : PlanarCell} (T : PlanarRefinement Q)
    (f : ∀ E : PlanarCell, PlanarRefinement E) {D : PlanarCell}
    (hD : D ∈ (T.graft f).leaves) : ∃ E ∈ T.leaves, D ∈ (f E).leaves := by
  induction T with
  | leaf Q => exact ⟨Q,by simp [leaves],hD⟩
  | node S L R ihL ihR =>
    rcases List.mem_append.mp hD with hl | hr
    · obtain ⟨E,he,hd⟩ := ihL hl
      exact ⟨E,List.mem_append.mpr (Or.inl he),hd⟩
    · obtain ⟨E,he,hd⟩ := ihR hr
      exact ⟨E,List.mem_append.mpr (Or.inr he),hd⟩

theorem seams_subset_graft {Q : PlanarCell} (T : PlanarRefinement Q)
    (f : ∀ E : PlanarCell, PlanarRefinement E) : T.seams ⊆ (T.graft f).seams := by
  induction T with
  | leaf Q => exact (f Q).boundary_subset_seams
  | node S L R ihL ihR => exact union_subset_union Subset.rfl (union_subset_union ihL ihR)

def Extends {Q : PlanarCell} (T U : PlanarRefinement Q) : Prop :=
  T.seams ⊆ U.seams ∧
    ∀ E ∈ U.leaves, ∃ F ∈ T.leaves, E.closed ⊆ F.closed

theorem graft_extends {Q : PlanarCell} (T : PlanarRefinement Q)
    (f : ∀ E : PlanarCell, PlanarRefinement E) : Extends T (T.graft f) := by
  refine ⟨T.seams_subset_graft f,?_⟩
  intro E he
  obtain ⟨F,hf,hef⟩ := T.graft_leaf_origin f he
  exact ⟨F,hf,(f F).leaf_closed_subset hef⟩

theorem extends_refl {Q : PlanarCell} (T : PlanarRefinement Q) : Extends T T :=
  ⟨Subset.rfl,fun E he => ⟨E,he,Subset.rfl⟩⟩

theorem extends_trans {Q : PlanarCell} {T U V : PlanarRefinement Q}
    (hTU : Extends T U) (hUV : Extends U V) : Extends T V := by
  refine ⟨hTU.1.trans hUV.1,?_⟩
  intro E he
  obtain ⟨F,hf,hef⟩ := hUV.2 E he
  obtain ⟨G,hg,hfg⟩ := hTU.2 F hf
  exact ⟨G,hg,hef.trans hfg⟩

/-- The elementary finite graft principle.  Geometry is supplied by the
unconditional mesh theorem below, rather than by this structural lemma. -/
theorem exists_graft_with_leaf_property {Q : PlanarCell} (T : PlanarRefinement Q)
    (P : PlanarCell → Prop)
    (h : ∀ E ∈ T.leaves, ∃ R : PlanarRefinement E, ∀ F ∈ R.leaves, P F) :
    ∃ U : PlanarRefinement Q, Extends T U ∧ ∀ F ∈ U.leaves, P F := by
  classical
  let f : ∀ E : PlanarCell, PlanarRefinement E := fun E =>
    if he : E ∈ T.leaves then Classical.choose (h E he) else .leaf E
  refine ⟨T.graft f,T.graft_extends f,?_⟩
  intro F hf
  obtain ⟨E,he,hfe⟩ := T.graft_leaf_origin f hf
  have hsmall := Classical.choose_spec (h E he)
  simpa only [f,dif_pos he] using hsmall F (by simpa only [f,dif_pos he] using hfe)

theorem leaves_cast {Q R : PlanarCell} (h : Q = R) (T : PlanarRefinement Q) :
    (h ▸ T).leaves = T.leaves := by
  subst R
  rfl

end PlanarRefinement

namespace PlanarCell

theorem eq_of_circle_eq {Q R : PlanarCell} (h : Q.circle = R.circle) : Q = R := by
  cases Q with
  | mk j hj =>
    cases R with
    | mk k hk =>
      change j = k at h
      cases h
      rfl

def map (F : Plane ≃ₜ Plane) (Q : PlanarCell) : PlanarCell where
  circle := { toFun := fun t => F (Q.circle t)
              continuous_toFun := F.continuous.comp Q.circle.continuous }
  embedded := F.isClosedEmbedding.comp Q.embedded

theorem map_boundary (F : Plane ≃ₜ Plane) (Q : PlanarCell) :
    (map F Q).boundary = F '' Q.boundary := by
  ext y
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨Q.circle t,mem_range_self t,rfl⟩
  · rintro ⟨x,⟨t,rfl⟩,rfl⟩
    exact mem_range_self t

theorem map_inside (F : Plane ≃ₜ Plane) (Q : PlanarCell) :
    (map F Q).inside = F '' Q.inside := by
  change Schoenflies.inside (map F Q).boundary = F '' Schoenflies.inside Q.boundary
  rw [map_boundary,← image_inside]

theorem map_closed (F : Plane ≃ₜ Plane) (Q : PlanarCell) :
    (map F Q).closed = F '' Q.closed := by
  change closure (map F Q).inside = F '' closure Q.inside
  rw [map_inside,← F.image_closure]

theorem map_symm (F : Plane ≃ₜ Plane) (Q : PlanarCell) :
    map F.symm (map F Q) = Q := by
  apply eq_of_circle_eq
  apply ContinuousMap.ext
  intro t
  change F.symm (F (Q.circle t)) = Q.circle t
  exact F.symm_apply_apply (Q.circle t)

end PlanarCell

def mappedPath (F : Plane ≃ₜ Plane) {a b : Plane} (η : Path a b) : Path (F a) (F b) where
  toFun t := F (η t)
  continuous_toFun := F.continuous.comp η.continuous
  source' := congrArg F η.source
  target' := congrArg F η.target

theorem range_mappedPath (F : Plane ≃ₜ Plane) {a b : Plane} (η : Path a b) :
    range (mappedPath F η) = F '' range η := by
  ext y
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨η t,mem_range_self t,rfl⟩
  · rintro ⟨x,⟨t,rfl⟩,rfl⟩
    exact mem_range_self t

namespace PlanarCutSplit

def map {Q : PlanarCell} (F : Plane ≃ₜ Plane) (S : PlanarCutSplit Q) :
    PlanarCutSplit (PlanarCell.map F Q) where
  left := PlanarCell.map F S.left
  right := PlanarCell.map F S.right
  cut := F '' S.cut
  left_in := by
    rw [PlanarCell.map_inside,PlanarCell.map_inside]
    exact image_mono S.left_in
  right_in := by
    rw [PlanarCell.map_inside,PlanarCell.map_inside]
    exact image_mono S.right_in
  child_disjoint := by
    rw [PlanarCell.map_inside,PlanarCell.map_inside]
    apply disjoint_left.mpr
    rintro y ⟨x,hx,rfl⟩ ⟨z,hz,he⟩
    exact disjoint_left.mp S.child_disjoint hx (F.injective he ▸ hz)
  closure_union := by
    rw [PlanarCell.map_closed,PlanarCell.map_closed,PlanarCell.map_closed,
      ← image_union,S.closure_union]
  closure_meet := by
    rw [PlanarCell.map_closed,PlanarCell.map_closed,← image_inter F.injective,S.closure_meet]
  circle_union := by
    rw [PlanarCell.map_boundary,PlanarCell.map_boundary,PlanarCell.map_boundary,
      ← image_union,S.circle_union,image_union]
  circle_meet := by
    rw [PlanarCell.map_boundary,PlanarCell.map_boundary,← image_inter F.injective,S.circle_meet]
  a := F S.a
  b := F S.b
  distinct := fun he => S.distinct (F.injective he)
  path := mappedPath F S.path
  embedded := F.isClosedEmbedding.comp S.embedded
  carrier_in := by
    rw [range_mappedPath,PlanarCell.map_closed]
    exact image_mono S.carrier_in
  interior_in := by
    intro t ht₀ ht₁
    rw [PlanarCell.map_inside]
    exact ⟨S.path t,S.interior_in t ht₀ ht₁,rfl⟩
  parent_meet := by
    rw [range_mappedPath,PlanarCell.map_boundary,← image_inter F.injective,S.parent_meet]
    simp only [image_insert_eq,image_singleton]
  cut_eq := by rw [range_mappedPath,S.cut_eq]

end PlanarCutSplit

namespace PlanarRefinement

def map {Q : PlanarCell} (F : Plane ≃ₜ Plane) (T : PlanarRefinement Q) :
    PlanarRefinement (PlanarCell.map F Q) :=
  match T with
  | .leaf Q => .leaf (PlanarCell.map F Q)
  | .node S L R => .node (S.map F) (L.map F) (R.map F)

theorem leaves_map {Q : PlanarCell} (F : Plane ≃ₜ Plane) (T : PlanarRefinement Q) :
    (T.map F).leaves = T.leaves.map (PlanarCell.map F) := by
  induction T with
  | leaf Q => rfl
  | node S L R ihL ihR => simp only [map,leaves,List.map_append,ihL,ihR]

theorem seams_map {Q : PlanarCell} (F : Plane ≃ₜ Plane) (T : PlanarRefinement Q) :
    (T.map F).seams = F '' T.seams := by
  induction T with
  | leaf Q => exact PlanarCell.map_boundary F Q
  | node S L R ihL ihR =>
    change F '' S.cut ∪ ((L.map F).seams ∪ (R.map F).seams) =
      F '' (S.cut ∪ (L.seams ∪ R.seams))
    rw [ihL,ihR,image_union,image_union]

end PlanarRefinement

/-! Whole rectangular cells and genuine midpoint cuts. -/

theorem rectangle_inside {Q : PlanarCell} {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hQ : Q.boundary = frontier (planeRect a b c d)) :
    Q.inside = planeOpenRect a b c d := by
  change Schoenflies.inside Q.boundary = _
  rw [hQ,inside_frontier_planeRect hab hcd]

theorem rectangle_closed {Q : PlanarCell} {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hQ : Q.boundary = frontier (planeRect a b c d)) :
    Q.closed = planeRect a b c d := by
  change closure (Schoenflies.inside Q.boundary) = _
  rw [hQ]
  simpa using (image_planeRect_eq_closure_inside (Homeomorph.refl Plane) hab hcd).symm

def rectangleChild (Q : PlanarCell) {a b c d a' b' c' d' : ℝ}
    (hab : a < b) (hcd : c < d) (hab' : a' < b') (hcd' : c' < d') : PlanarCell :=
  PlanarCell.map ((planeRectMap hab hcd).symm.trans (planeRectMap hab' hcd')) Q

theorem rectangleChild_boundary (Q : PlanarCell) {a b c d a' b' c' d' : ℝ}
    (hab : a < b) (hcd : c < d) (hab' : a' < b') (hcd' : c' < d')
    (hQ : Q.boundary = frontier (planeRect a b c d)) :
    (rectangleChild Q hab hcd hab' hcd').boundary = frontier (planeRect a' b' c' d') := by
  let F := (planeRectMap hab hcd).symm.trans (planeRectMap hab' hcd')
  have hcancel : (planeRectMap hab hcd).symm '' planeRect a b c d =
      Schoenflies.Plane.closedSquare 0 1 := by
    rw [← planeRectMap_image_closedSquare hab hcd,image_image]
    simp only [Homeomorph.symm_apply_apply,image_id']
  have hrect : F '' planeRect a b c d = planeRect a' b' c' d' := by
    calc
      F '' planeRect a b c d =
          planeRectMap hab' hcd' '' ((planeRectMap hab hcd).symm '' planeRect a b c d) := by
        change (fun x : Plane => planeRectMap hab' hcd' ((planeRectMap hab hcd).symm x)) ''
          planeRect a b c d = _
        exact (image_image (planeRectMap hab' hcd') (planeRectMap hab hcd).symm
          (planeRect a b c d)).symm
      _ = planeRectMap hab' hcd' '' Schoenflies.Plane.closedSquare 0 1 := by rw [hcancel]
      _ = planeRect a' b' c' d' := planeRectMap_image_closedSquare hab' hcd'
  change (PlanarCell.map F Q).boundary = _
  rw [PlanarCell.map_boundary,hQ,F.image_frontier,hrect]

def verticalPath (m c d : ℝ) : Path (Schoenflies.Plane.mk m c) (Schoenflies.Plane.mk m d) where
  toFun t := (1 - (t : ℝ)) • Schoenflies.Plane.mk m c + (t : ℝ) • Schoenflies.Plane.mk m d
  continuous_toFun := ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
    (continuous_subtype_val.smul continuous_const)
  source' := by simp
  target' := by simp

theorem verticalPath_zero (m c d : ℝ) (t : unitInterval) : verticalPath m c d t 0 = m := by
  simp [verticalPath,Schoenflies.Plane.mk,smul_eq_mul]
  ring

theorem verticalPath_one (m c d : ℝ) (t : unitInterval) :
    verticalPath m c d t 1 = c + (d - c) * (t : ℝ) := by
  simp [verticalPath,Schoenflies.Plane.mk,smul_eq_mul]
  ring

theorem verticalPath_embedded (m : ℝ) {c d : ℝ} (hcd : c < d) :
    IsClosedEmbedding (verticalPath m c d) := by
  have hi : Function.Injective (verticalPath m c d) := by
    intro s t he
    have hh := congrArg (fun x : Plane => x 1) he
    rw [verticalPath_one,verticalPath_one] at hh
    apply Subtype.ext
    exact mul_left_cancel₀ (ne_of_gt (sub_pos.mpr hcd)) (by linarith [hh])
  exact IsClosedEmbedding.of_continuous_injective_isClosedMap
    (verticalPath m c d).continuous hi (verticalPath m c d).continuous.isClosedMap

theorem range_verticalPath (m : ℝ) {c d : ℝ} (hcd : c < d) :
    range (verticalPath m c d) = planeRect m m c d := by
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    change m ≤ verticalPath m c d t 0 ∧ verticalPath m c d t 0 ≤ m ∧
      c ≤ verticalPath m c d t 1 ∧ verticalPath m c d t 1 ≤ d
    rw [verticalPath_zero,verticalPath_one]
    exact ⟨le_rfl,le_rfl,
      by nlinarith [mul_nonneg (sub_nonneg.mpr hcd.le) t.property.1],
      by nlinarith [mul_nonneg (sub_nonneg.mpr hcd.le) (sub_nonneg.mpr t.property.2)]⟩
  · rintro ⟨hx₀,hx₁,hx₂,hx₃⟩
    have hdc : 0 < d - c := sub_pos.mpr hcd
    let t : unitInterval := ⟨(x 1 - c) / (d - c),
      div_nonneg (by linarith) hdc.le,(div_le_one hdc).mpr (by linarith)⟩
    refine ⟨t,?_⟩
    ext i
    fin_cases i
    · change verticalPath m c d t 0 = x 0
      rw [verticalPath_zero]
      exact le_antisymm hx₀ hx₁
    · change verticalPath m c d t 1 = x 1
      rw [verticalPath_one]
      dsimp [t]
      field_simp [ne_of_gt hdc]
      ring

def horizontalPath (a b m : ℝ) : Path (Schoenflies.Plane.mk a m) (Schoenflies.Plane.mk b m) where
  toFun t := (1 - (t : ℝ)) • Schoenflies.Plane.mk a m + (t : ℝ) • Schoenflies.Plane.mk b m
  continuous_toFun := ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
    (continuous_subtype_val.smul continuous_const)
  source' := by simp
  target' := by simp

theorem horizontalPath_zero (a b m : ℝ) (t : unitInterval) :
    horizontalPath a b m t 0 = a + (b - a) * (t : ℝ) := by
  simp [horizontalPath,Schoenflies.Plane.mk,smul_eq_mul]
  ring

theorem horizontalPath_one (a b m : ℝ) (t : unitInterval) : horizontalPath a b m t 1 = m := by
  simp [horizontalPath,Schoenflies.Plane.mk,smul_eq_mul]
  ring

theorem horizontalPath_embedded {a b : ℝ} (hab : a < b) (m : ℝ) :
    IsClosedEmbedding (horizontalPath a b m) := by
  have hi : Function.Injective (horizontalPath a b m) := by
    intro s t he
    have hh := congrArg (fun x : Plane => x 0) he
    rw [horizontalPath_zero,horizontalPath_zero] at hh
    apply Subtype.ext
    exact mul_left_cancel₀ (ne_of_gt (sub_pos.mpr hab)) (by linarith [hh])
  exact IsClosedEmbedding.of_continuous_injective_isClosedMap
    (horizontalPath a b m).continuous hi (horizontalPath a b m).continuous.isClosedMap

theorem range_horizontalPath {a b : ℝ} (hab : a < b) (m : ℝ) :
    range (horizontalPath a b m) = planeRect a b m m := by
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    change a ≤ horizontalPath a b m t 0 ∧ horizontalPath a b m t 0 ≤ b ∧
      m ≤ horizontalPath a b m t 1 ∧ horizontalPath a b m t 1 ≤ m
    rw [horizontalPath_zero,horizontalPath_one]
    exact ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) t.property.1],
      by nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr t.property.2)],
      le_rfl,le_rfl⟩
  · rintro ⟨hx₀,hx₁,hx₂,hx₃⟩
    have hba : 0 < b - a := sub_pos.mpr hab
    let t : unitInterval := ⟨(x 0 - a) / (b - a),
      div_nonneg (by linarith) hba.le,(div_le_one hba).mpr (by linarith)⟩
    refine ⟨t,?_⟩
    ext i
    fin_cases i
    · change horizontalPath a b m t 0 = x 0
      rw [horizontalPath_zero]
      dsimp [t]
      field_simp [ne_of_gt hba]
      ring
    · change horizontalPath a b m t 1 = x 1
      rw [horizontalPath_one]
      exact le_antisymm hx₂ hx₃

theorem rect_vertical_union {a b c d m : ℝ} (ham : a ≤ m) (hmb : m ≤ b) :
    planeRect a m c d ∪ planeRect m b c d = planeRect a b c d := by
  ext x
  constructor
  · rintro (⟨ha,hm,hc,hd⟩ | ⟨hm,hb,hc,hd⟩)
    · exact ⟨ha,hm.trans hmb,hc,hd⟩
    · exact ⟨ham.trans hm,hb,hc,hd⟩
  · rintro ⟨ha,hb,hc,hd⟩
    rcases le_total (x 0) m with hm | hm
    · exact Or.inl ⟨ha,hm,hc,hd⟩
    · exact Or.inr ⟨hm,hb,hc,hd⟩

theorem rect_vertical_inter {a b c d m : ℝ} (ham : a ≤ m) (hmb : m ≤ b) :
    planeRect a m c d ∩ planeRect m b c d = planeRect m m c d := by
  ext x
  constructor
  · rintro ⟨⟨ha,hm,hc,hd⟩,⟨hm',hb,hc',hd'⟩⟩
    exact ⟨hm',hm,hc,hd⟩
  · rintro ⟨hm,hm',hc,hd⟩
    exact ⟨⟨ham.trans hm,hm',hc,hd⟩,⟨hm,hm'.trans hmb,hc,hd⟩⟩

theorem frontier_rect_vertical_inter {a b c d m : ℝ}
    (ham : a < m) (hmb : m < b) (hcd : c < d) :
    frontier (planeRect a m c d) ∩ frontier (planeRect m b c d) = planeRect m m c d := by
  ext x
  constructor
  · rintro ⟨hl,hr⟩
    exact (rect_vertical_inter ham.le hmb.le).subset
      ⟨((mem_frontier_planeRect ham hcd).mp hl).1,
        ((mem_frontier_planeRect hmb hcd).mp hr).1⟩
  · rintro ⟨hm,hm',hc,hd⟩
    have he : x 0 = m := le_antisymm hm' hm
    exact ⟨(mem_frontier_planeRect ham hcd).mpr
      ⟨⟨ham.le.trans hm,hm',hc,hd⟩,Or.inr (Or.inl he)⟩,
      (mem_frontier_planeRect hmb hcd).mpr
      ⟨⟨hm,hm'.trans hmb.le,hc,hd⟩,Or.inl he⟩⟩

theorem frontier_rect_vertical_union {a b c d m : ℝ}
    (ham : a < m) (hmb : m < b) (hcd : c < d) :
    frontier (planeRect a m c d) ∪ frontier (planeRect m b c d) =
      frontier (planeRect a b c d) ∪ planeRect m m c d := by
  have hab := ham.trans hmb
  ext x
  constructor
  · rintro (hl | hr)
    · obtain ⟨⟨ha,hm,hc,hd⟩,hf⟩ := (mem_frontier_planeRect ham hcd).mp hl
      rcases hf with he | he | he | he
      · exact Or.inl ((mem_frontier_planeRect hab hcd).mpr
          ⟨⟨ha,hm.trans hmb.le,hc,hd⟩,Or.inl he⟩)
      · exact Or.inr ⟨he.ge,he.le,hc,hd⟩
      · exact Or.inl ((mem_frontier_planeRect hab hcd).mpr
          ⟨⟨ha,hm.trans hmb.le,hc,hd⟩,Or.inr (Or.inr (Or.inl he))⟩)
      · exact Or.inl ((mem_frontier_planeRect hab hcd).mpr
          ⟨⟨ha,hm.trans hmb.le,hc,hd⟩,Or.inr (Or.inr (Or.inr he))⟩)
    · obtain ⟨⟨hm,hb,hc,hd⟩,hf⟩ := (mem_frontier_planeRect hmb hcd).mp hr
      rcases hf with he | he | he | he
      · exact Or.inr ⟨he.ge,he.le,hc,hd⟩
      · exact Or.inl ((mem_frontier_planeRect hab hcd).mpr
          ⟨⟨ham.le.trans hm,hb,hc,hd⟩,Or.inr (Or.inl he)⟩)
      · exact Or.inl ((mem_frontier_planeRect hab hcd).mpr
          ⟨⟨ham.le.trans hm,hb,hc,hd⟩,Or.inr (Or.inr (Or.inl he))⟩)
      · exact Or.inl ((mem_frontier_planeRect hab hcd).mpr
          ⟨⟨ham.le.trans hm,hb,hc,hd⟩,Or.inr (Or.inr (Or.inr he))⟩)
  · rintro (hp | hcut)
    · obtain ⟨⟨ha,hb,hc,hd⟩,hf⟩ := (mem_frontier_planeRect hab hcd).mp hp
      rcases le_total (x 0) m with hm | hm
      · apply Or.inl
        apply (mem_frontier_planeRect ham hcd).mpr
        refine ⟨⟨ha,hm,hc,hd⟩,?_⟩
        rcases hf with he | he | he | he
        · exact Or.inl he
        · exfalso; linarith
        · exact Or.inr (Or.inr (Or.inl he))
        · exact Or.inr (Or.inr (Or.inr he))
      · apply Or.inr
        apply (mem_frontier_planeRect hmb hcd).mpr
        refine ⟨⟨hm,hb,hc,hd⟩,?_⟩
        rcases hf with he | he | he | he
        · exfalso; linarith
        · exact Or.inr (Or.inl he)
        · exact Or.inr (Or.inr (Or.inl he))
        · exact Or.inr (Or.inr (Or.inr he))
    · obtain ⟨hm,hm',hc,hd⟩ := hcut
      exact Or.inl ((mem_frontier_planeRect ham hcd).mpr
        ⟨⟨ham.le.trans hm,hm',hc,hd⟩,Or.inr (Or.inl (le_antisymm hm' hm))⟩)

theorem rect_horizontal_union {a b c d m : ℝ} (hcm : c ≤ m) (hmd : m ≤ d) :
    planeRect a b c m ∪ planeRect a b m d = planeRect a b c d := by
  ext x
  have h : Schoenflies.Plane.mk (x 1) (x 0) ∈ planeRect c m a b ∪ planeRect m d a b ↔
      Schoenflies.Plane.mk (x 1) (x 0) ∈ planeRect c d a b := by
    rw [rect_vertical_union hcm hmd]
  simpa [planeRect,Schoenflies.Plane.mk,and_assoc,and_left_comm,and_comm] using h

theorem rect_horizontal_inter {a b c d m : ℝ} (hcm : c ≤ m) (hmd : m ≤ d) :
    planeRect a b c m ∩ planeRect a b m d = planeRect a b m m := by
  ext x
  have h : Schoenflies.Plane.mk (x 1) (x 0) ∈ planeRect c m a b ∩ planeRect m d a b ↔
      Schoenflies.Plane.mk (x 1) (x 0) ∈ planeRect m m a b := by
    rw [rect_vertical_inter hcm hmd]
  simpa [planeRect,Schoenflies.Plane.mk,and_assoc,and_left_comm,and_comm] using h

theorem frontier_rect_horizontal_inter {a b c d m : ℝ}
    (hab : a < b) (hcm : c < m) (hmd : m < d) :
    frontier (planeRect a b c m) ∩ frontier (planeRect a b m d) = planeRect a b m m := by
  ext x
  simp only [mem_inter_iff,mem_frontier_planeRect hab hcm,
    mem_frontier_planeRect hab hmd]
  have h : Schoenflies.Plane.mk (x 1) (x 0) ∈
      frontier (planeRect c m a b) ∩ frontier (planeRect m d a b) ↔
      Schoenflies.Plane.mk (x 1) (x 0) ∈ planeRect m m a b := by
    rw [frontier_rect_vertical_inter hcm hmd hab]
  simp only [mem_inter_iff,mem_frontier_planeRect hcm hab,
    mem_frontier_planeRect hmd hab] at h
  simpa [planeRect,Schoenflies.Plane.mk,and_assoc,and_left_comm,and_comm,
    or_assoc,or_left_comm,or_comm] using h

theorem frontier_rect_horizontal_union {a b c d m : ℝ}
    (hab : a < b) (hcm : c < m) (hmd : m < d) :
    frontier (planeRect a b c m) ∪ frontier (planeRect a b m d) =
      frontier (planeRect a b c d) ∪ planeRect a b m m := by
  ext x
  simp only [mem_union,mem_frontier_planeRect hab hcm,mem_frontier_planeRect hab hmd,
    mem_frontier_planeRect hab (hcm.trans hmd)]
  have h : Schoenflies.Plane.mk (x 1) (x 0) ∈
      frontier (planeRect c m a b) ∪ frontier (planeRect m d a b) ↔
      Schoenflies.Plane.mk (x 1) (x 0) ∈
        frontier (planeRect c d a b) ∪ planeRect m m a b := by
    rw [frontier_rect_vertical_union hcm hmd hab]
  simp only [mem_union,mem_frontier_planeRect hcm hab,
    mem_frontier_planeRect hmd hab,mem_frontier_planeRect (hcm.trans hmd) hab] at h
  simpa [planeRect,Schoenflies.Plane.mk,
    and_assoc,and_left_comm,and_comm,or_assoc,or_left_comm,or_comm] using h

theorem interval_pos {t : unitInterval} (ht : t ≠ 0) : 0 < (t : ℝ) :=
  lt_of_le_of_ne t.property.1 (fun he => ht (Subtype.ext he.symm))

theorem interval_lt_one {t : unitInterval} (ht : t ≠ 1) : (t : ℝ) < 1 :=
  lt_of_le_of_ne t.property.2 (fun he => ht (Subtype.ext he))

/-- The WHOLE vertical midpoint segment partitions the WHOLE closed
rectangle into two actual Jordan children. -/
def verticalSplit (Q : PlanarCell) {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hQ : Q.boundary = frontier (planeRect a b c d)) : PlanarCutSplit Q := by
  let m := (a + b) / 2
  have ham : a < m := by dsimp [m]; linarith
  have hmb : m < b := by dsimp [m]; linarith
  let L := rectangleChild Q hab hcd ham hcd
  let R := rectangleChild Q hab hcd hmb hcd
  have hL : L.boundary = frontier (planeRect a m c d) :=
    rectangleChild_boundary Q hab hcd ham hcd hQ
  have hR : R.boundary = frontier (planeRect m b c d) :=
    rectangleChild_boundary Q hab hcd hmb hcd hQ
  let η := verticalPath m c d
  have hη : IsClosedEmbedding η := verticalPath_embedded m hcd
  have hin : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → η t ∈ Q.inside := by
    intro t ht₀ ht₁
    rw [rectangle_inside hab hcd hQ]
    change a < η t 0 ∧ η t 0 < b ∧ c < η t 1 ∧ η t 1 < d
    rw [verticalPath_zero,verticalPath_one]
    exact ⟨ham,hmb,
      by nlinarith [mul_pos (sub_pos.mpr hcd) (interval_pos ht₀)],
      by nlinarith [mul_pos (sub_pos.mpr hcd) (sub_pos.mpr (interval_lt_one ht₁))]⟩
  have ha : Schoenflies.Plane.mk m c ∈ Q.boundary := by
    rw [hQ,mem_frontier_planeRect hab hcd]
    simpa [planeRect,Schoenflies.Plane.mk] using
      (show (a ≤ m ∧ m ≤ b ∧ c ≤ c ∧ c ≤ d) ∧
        (m = a ∨ m = b ∨ c = c ∨ c = d) from
        ⟨⟨ham.le,hmb.le,le_rfl,hcd.le⟩,Or.inr (Or.inr (Or.inl rfl))⟩)
  have hb : Schoenflies.Plane.mk m d ∈ Q.boundary := by
    rw [hQ,mem_frontier_planeRect hab hcd]
    simpa [planeRect,Schoenflies.Plane.mk] using
      (show (a ≤ m ∧ m ≤ b ∧ c ≤ d ∧ d ≤ d) ∧
        (m = a ∨ m = b ∨ d = c ∨ d = d) from
        ⟨⟨ham.le,hmb.le,hcd.le,le_rfl⟩,Or.inr (Or.inr (Or.inr rfl))⟩)
  have harc : Schoenflies.IsArcBetween (range η)
      (Schoenflies.Plane.mk m c) (Schoenflies.Plane.mk m d) := by
    simpa only [η.source,η.target] using
      Schoenflies.isArcBetween_range_of_isEmbedding hη.isEmbedding
  have hdiff : range η \ {Schoenflies.Plane.mk m c,Schoenflies.Plane.mk m d} ⊆ Q.inside := by
    rintro x ⟨⟨t,rfl⟩,hn⟩
    exact hin t
      (fun ht => hn (Or.inl ((congrArg η ht).trans η.source)))
      (fun ht => hn (Or.inr ((congrArg η ht).trans η.target)))
  refine {
    left := L
    right := R
    cut := planeRect m m c d
    left_in := ?_
    right_in := ?_
    child_disjoint := ?_
    closure_union := ?_
    closure_meet := ?_
    circle_union := ?_
    circle_meet := ?_
    a := Schoenflies.Plane.mk m c
    b := Schoenflies.Plane.mk m d
    distinct := ?_
    path := η
    embedded := hη
    carrier_in := ?_
    interior_in := hin
    parent_meet := arc_inter_curve_eq_pair harc ha hb hdiff
    cut_eq := (range_verticalPath m hcd).symm }
  · rw [rectangle_inside ham hcd hL,rectangle_inside hab hcd hQ]
    rintro x ⟨ha,hm,hc,hd⟩
    exact ⟨ha,hm.trans hmb,hc,hd⟩
  · rw [rectangle_inside hmb hcd hR,rectangle_inside hab hcd hQ]
    rintro x ⟨hm,hb,hc,hd⟩
    exact ⟨ham.trans hm,hb,hc,hd⟩
  · rw [rectangle_inside ham hcd hL,rectangle_inside hmb hcd hR]
    apply disjoint_left.mpr
    rintro x ⟨ha,hm,hc,hd⟩ ⟨hm',hb,hc',hd'⟩
    linarith
  · rw [rectangle_closed ham hcd hL,rectangle_closed hmb hcd hR,
      rectangle_closed hab hcd hQ]
    exact rect_vertical_union ham.le hmb.le
  · rw [rectangle_closed ham hcd hL,rectangle_closed hmb hcd hR]
    exact rect_vertical_inter ham.le hmb.le
  · rw [hL,hR,hQ]
    exact frontier_rect_vertical_union ham hmb hcd
  · rw [hL,hR]
    exact frontier_rect_vertical_inter ham hmb hcd
  · intro he
    have hh := congrArg (fun x : Plane => x 1) he
    simp [Schoenflies.Plane.mk] at hh
    linarith
  · change range (verticalPath m c d) ⊆ Q.closed
    rw [range_verticalPath m hcd,rectangle_closed hab hcd hQ]
    rintro x ⟨hm,hm',hc,hd⟩
    exact ⟨ham.le.trans hm,hm'.trans hmb.le,hc,hd⟩

theorem verticalSplit_left_boundary (Q : PlanarCell) {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) (hQ : Q.boundary = frontier (planeRect a b c d)) :
    (verticalSplit Q hab hcd hQ).left.boundary = frontier (planeRect a ((a+b)/2) c d) :=
  rectangleChild_boundary Q (a' := a) (b' := (a+b)/2) (c' := c) (d' := d)
    hab hcd (by linarith) hcd hQ

theorem verticalSplit_right_boundary (Q : PlanarCell) {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) (hQ : Q.boundary = frontier (planeRect a b c d)) :
    (verticalSplit Q hab hcd hQ).right.boundary = frontier (planeRect ((a+b)/2) b c d) :=
  rectangleChild_boundary Q (a' := (a+b)/2) (b' := b) (c' := c) (d' := d)
    hab hcd (by linarith) hcd hQ

/-- The horizontal midpoint segment is also an actual full crosscut;
its child closures include the whole segment and all inherited edges. -/
def horizontalSplit (Q : PlanarCell) {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hQ : Q.boundary = frontier (planeRect a b c d)) : PlanarCutSplit Q := by
  let m := (c + d) / 2
  have hcm : c < m := by dsimp [m]; linarith
  have hmd : m < d := by dsimp [m]; linarith
  let L := rectangleChild Q hab hcd hab hcm
  let R := rectangleChild Q hab hcd hab hmd
  have hL : L.boundary = frontier (planeRect a b c m) :=
    rectangleChild_boundary Q hab hcd hab hcm hQ
  have hR : R.boundary = frontier (planeRect a b m d) :=
    rectangleChild_boundary Q hab hcd hab hmd hQ
  let η := horizontalPath a b m
  have hη : IsClosedEmbedding η := horizontalPath_embedded hab m
  have hin : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → η t ∈ Q.inside := by
    intro t ht₀ ht₁
    rw [rectangle_inside hab hcd hQ]
    change a < η t 0 ∧ η t 0 < b ∧ c < η t 1 ∧ η t 1 < d
    rw [horizontalPath_zero,horizontalPath_one]
    exact ⟨by nlinarith [mul_pos (sub_pos.mpr hab) (interval_pos ht₀)],
      by nlinarith [mul_pos (sub_pos.mpr hab) (sub_pos.mpr (interval_lt_one ht₁))],hcm,hmd⟩
  have ha : Schoenflies.Plane.mk a m ∈ Q.boundary := by
    rw [hQ,mem_frontier_planeRect hab hcd]
    simpa [planeRect,Schoenflies.Plane.mk] using
      (show (a ≤ a ∧ a ≤ b ∧ c ≤ m ∧ m ≤ d) ∧
        (a = a ∨ a = b ∨ m = c ∨ m = d) from
        ⟨⟨le_rfl,hab.le,hcm.le,hmd.le⟩,Or.inl rfl⟩)
  have hb : Schoenflies.Plane.mk b m ∈ Q.boundary := by
    rw [hQ,mem_frontier_planeRect hab hcd]
    simpa [planeRect,Schoenflies.Plane.mk] using
      (show (a ≤ b ∧ b ≤ b ∧ c ≤ m ∧ m ≤ d) ∧
        (b = a ∨ b = b ∨ m = c ∨ m = d) from
        ⟨⟨hab.le,le_rfl,hcm.le,hmd.le⟩,Or.inr (Or.inl rfl)⟩)
  have harc : Schoenflies.IsArcBetween (range η)
      (Schoenflies.Plane.mk a m) (Schoenflies.Plane.mk b m) := by
    simpa only [η.source,η.target] using
      Schoenflies.isArcBetween_range_of_isEmbedding hη.isEmbedding
  have hdiff : range η \ {Schoenflies.Plane.mk a m,Schoenflies.Plane.mk b m} ⊆ Q.inside := by
    rintro x ⟨⟨t,rfl⟩,hn⟩
    exact hin t
      (fun ht => hn (Or.inl ((congrArg η ht).trans η.source)))
      (fun ht => hn (Or.inr ((congrArg η ht).trans η.target)))
  refine {
    left := L
    right := R
    cut := planeRect a b m m
    left_in := ?_
    right_in := ?_
    child_disjoint := ?_
    closure_union := ?_
    closure_meet := ?_
    circle_union := ?_
    circle_meet := ?_
    a := Schoenflies.Plane.mk a m
    b := Schoenflies.Plane.mk b m
    distinct := ?_
    path := η
    embedded := hη
    carrier_in := ?_
    interior_in := hin
    parent_meet := arc_inter_curve_eq_pair harc ha hb hdiff
    cut_eq := (range_horizontalPath hab m).symm }
  · rw [rectangle_inside hab hcm hL,rectangle_inside hab hcd hQ]
    rintro x ⟨ha,hb,hc,hm⟩
    exact ⟨ha,hb,hc,hm.trans hmd⟩
  · rw [rectangle_inside hab hmd hR,rectangle_inside hab hcd hQ]
    rintro x ⟨ha,hb,hm,hd⟩
    exact ⟨ha,hb,hcm.trans hm,hd⟩
  · rw [rectangle_inside hab hcm hL,rectangle_inside hab hmd hR]
    apply disjoint_left.mpr
    rintro x ⟨ha,hb,hc,hm⟩ ⟨ha',hb',hm',hd⟩
    linarith
  · rw [rectangle_closed hab hcm hL,rectangle_closed hab hmd hR,
      rectangle_closed hab hcd hQ]
    exact rect_horizontal_union hcm.le hmd.le
  · rw [rectangle_closed hab hcm hL,rectangle_closed hab hmd hR]
    exact rect_horizontal_inter hcm.le hmd.le
  · rw [hL,hR,hQ]
    exact frontier_rect_horizontal_union hab hcm hmd
  · rw [hL,hR]
    exact frontier_rect_horizontal_inter hab hcm hmd
  · intro he
    have hh := congrArg (fun x : Plane => x 0) he
    simp [Schoenflies.Plane.mk] at hh
    linarith
  · change range (horizontalPath a b m) ⊆ Q.closed
    rw [range_horizontalPath hab m,rectangle_closed hab hcd hQ]
    rintro x ⟨ha,hb,hm,hm'⟩
    exact ⟨ha,hb,hcm.le.trans hm,hm'.trans hmd.le⟩

theorem horizontalSplit_left_boundary (Q : PlanarCell) {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) (hQ : Q.boundary = frontier (planeRect a b c d)) :
    (horizontalSplit Q hab hcd hQ).left.boundary = frontier (planeRect a b c ((c+d)/2)) :=
  rectangleChild_boundary Q (a' := a) (b' := b) (c' := c) (d' := (c+d)/2)
    hab hcd hab (by linarith) hQ

theorem horizontalSplit_right_boundary (Q : PlanarCell) {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) (hQ : Q.boundary = frontier (planeRect a b c d)) :
    (horizontalSplit Q hab hcd hQ).right.boundary = frontier (planeRect a b ((c+d)/2) d) :=
  rectangleChild_boundary Q (a' := a) (b' := b) (c' := (c+d)/2) (d' := d)
    hab hcd hab (by linarith) hQ

/-! A finite binary tree realizing the complete dyadic rectangle grid. -/

def RectangleSize (Q : PlanarCell) (u v : ℝ) : Prop :=
  ∃ a b c d : ℝ, a < b ∧ c < d ∧
    Q.boundary = frontier (planeRect a b c d) ∧ b - a = u ∧ d - c = v

def rectangleQuarter (Q : PlanarCell) {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hQ : Q.boundary = frontier (planeRect a b c d)) : PlanarRefinement Q :=
  let S := verticalSplit Q hab hcd hQ
  let L := horizontalSplit S.left (a := a) (b := (a+b)/2) (c := c) (d := d)
    (by linarith) hcd (verticalSplit_left_boundary Q hab hcd hQ)
  let R := horizontalSplit S.right (a := (a+b)/2) (b := b) (c := c) (d := d)
    (by linarith) hcd (verticalSplit_right_boundary Q hab hcd hQ)
  .node S (.node L (.leaf L.left) (.leaf L.right))
    (.node R (.leaf R.left) (.leaf R.right))

theorem rectangleQuarter_size (Q : PlanarCell) {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) (hQ : Q.boundary = frontier (planeRect a b c d)) :
    ∀ E ∈ (rectangleQuarter Q hab hcd hQ).leaves, RectangleSize E ((b-a)/2) ((d-c)/2) := by
  let m := (a+b)/2
  let n := (c+d)/2
  have ham : a < m := by dsimp [m]; linarith
  have hmb : m < b := by dsimp [m]; linarith
  have hcn : c < n := by dsimp [n]; linarith
  have hnd : n < d := by dsimp [n]; linarith
  let S := verticalSplit Q hab hcd hQ
  have hL : S.left.boundary = frontier (planeRect a m c d) :=
    verticalSplit_left_boundary Q hab hcd hQ
  have hR : S.right.boundary = frontier (planeRect m b c d) :=
    verticalSplit_right_boundary Q hab hcd hQ
  let L := horizontalSplit S.left ham hcd hL
  let R := horizontalSplit S.right hmb hcd hR
  intro E he
  change E ∈ (PlanarRefinement.node S
    (.node L (.leaf L.left) (.leaf L.right))
    (.node R (.leaf R.left) (.leaf R.right))).leaves at he
  simp only [PlanarRefinement.leaves,List.mem_append,List.mem_singleton] at he
  rcases he with (he | he) | (he | he)
  · subst E
    refine ⟨a,m,c,n,ham,hcn,horizontalSplit_left_boundary S.left ham hcd hL,?_,?_⟩
    · dsimp [m]; ring
    · dsimp [n]; ring
  · subst E
    refine ⟨a,m,n,d,ham,hnd,horizontalSplit_right_boundary S.left ham hcd hL,?_,?_⟩
    · dsimp [m]; ring
    · dsimp [n]; ring
  · subst E
    refine ⟨m,b,c,n,hmb,hcn,horizontalSplit_left_boundary S.right hmb hcd hR,?_,?_⟩
    · dsimp [m]; ring
    · dsimp [n]; ring
  · subst E
    refine ⟨m,b,n,d,hmb,hnd,horizontalSplit_right_boundary S.right hmb hcd hR,?_,?_⟩
    · dsimp [m]; ring
    · dsimp [n]; ring

/-- An actual finite sequential-crosscut grid at every depth.  The two
width equalities are asserted for entire rectangular closed leaves. -/
theorem exists_rectangle_grid (n : ℕ) (Q : PlanarCell) {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) (hQ : Q.boundary = frontier (planeRect a b c d)) :
    ∃ T : PlanarRefinement Q,
      ∀ E ∈ T.leaves, RectangleSize E ((b-a)*(1/2 : ℝ)^n) ((d-c)*(1/2 : ℝ)^n) := by
  induction n generalizing Q a b c d with
  | zero =>
    refine ⟨.leaf Q,?_⟩
    intro E he
    have heq : E = Q := List.mem_singleton.mp he
    subst E
    exact ⟨a,b,c,d,hab,hcd,hQ,by simp,by simp⟩
  | succ n ih =>
    let A := rectangleQuarter Q hab hcd hQ
    have hA : ∀ E ∈ A.leaves, RectangleSize E ((b-a)/2) ((d-c)/2) :=
      rectangleQuarter_size Q hab hcd hQ
    have hnext : ∀ E ∈ A.leaves, ∃ R : PlanarRefinement E,
        ∀ F ∈ R.leaves, RectangleSize F ((b-a)*(1/2 : ℝ)^(n+1))
          ((d-c)*(1/2 : ℝ)^(n+1)) := by
      intro E he
      obtain ⟨a',b',c',d',hab',hcd',hE,hw,hv⟩ := hA E he
      obtain ⟨R,hR⟩ := ih E hab' hcd' hE
      have hw' : (b'-a')*(1/2 : ℝ)^n = (b-a)*(1/2 : ℝ)^(n+1) := by
        rw [hw,pow_succ]
        ring
      have hv' : (d'-c')*(1/2 : ℝ)^n = (d-c)*(1/2 : ℝ)^(n+1) := by
        rw [hv,pow_succ]
        ring
      refine ⟨R,?_⟩
      intro F hf
      simpa only [hw',hv'] using hR F hf
    obtain ⟨U,_hAU,hU⟩ := A.exists_graft_with_leaf_property
      (fun E => RectangleSize E ((b-a)*(1/2 : ℝ)^(n+1)) ((d-c)*(1/2 : ℝ)^(n+1))) hnext
    exact ⟨U,hU⟩

theorem rectangle_size_dist_le {Q : PlanarCell} {u v : ℝ} (hQ : RectangleSize Q u v)
    {x y : Plane} (hx : x ∈ Q.closed) (hy : y ∈ Q.closed) :
    dist x y ≤ Real.sqrt 2 * max u v := by
  obtain ⟨a,b,c,d,hab,hcd,hboundary,hw,hv⟩ := hQ
  rw [rectangle_closed hab hcd hboundary] at hx hy
  obtain ⟨hx₀,hx₁,hx₂,hx₃⟩ := hx
  obtain ⟨hy₀,hy₁,hy₂,hy₃⟩ := hy
  have h₀ : |x 0-y 0| ≤ u := abs_le.mpr ⟨by linarith,by linarith⟩
  have h₁ : |x 1-y 1| ≤ v := abs_le.mpr ⟨by linarith,by linarith⟩
  exact Schoenflies.dist_le_of_supNorm_bounds
    (h₀.trans (le_max_left u v)) (h₁.trans (le_max_right u v))

/-! Transport only in the genuine plane, with whole closed-leaf control. -/

theorem exists_normalizing_plane_homeomorph (Q : PlanarCell) :
    ∃ F : Plane ≃ₜ Plane,
      (PlanarCell.map F Q).boundary = frontier (planeRect (-1) 1 (-1) 1) := by
  have hsq : Schoenflies.IsJordanCurve (frontier (planeRect (-1) 1 (-1) 1)) :=
    isJordanCurve_frontier_planeRect (by norm_num) (by norm_num)
  obtain ⟨e⟩ := Q.jordan.homeomorph hsq
  obtain ⟨F,hF⟩ := Schoenflies.jordan_schoenflies_of_homeomorph Q.jordan hsq e
  refine ⟨F,?_⟩
  rw [PlanarCell.map_boundary]
  apply Subset.antisymm
  · rintro y ⟨x,hx,rfl⟩
    have hh := hF ⟨x,hx⟩
    rw [hh]
    exact (e ⟨x,hx⟩).property
  · intro y hy
    obtain ⟨x,hx⟩ := e.surjective ⟨y,hy⟩
    refine ⟨x,x.property,?_⟩
    exact (hF x).trans (congrArg Subtype.val hx)

/-- Every genuine planar Jordan cell has an actual finite binary
crosscut tree whose WHOLE closed leaves have diameter below ε.
No mesh, finite triangulation, or cell chart is supplied by the caller. -/
theorem exists_closed_mesh (Q : PlanarCell) (ε : ℝ) (hε : 0 < ε) :
    ∃ T : PlanarRefinement Q, ∀ E ∈ T.leaves,
      Metric.diam E.closed < ε ∧ ∀ x ∈ E.closed, ∀ y ∈ E.closed, dist x y < ε := by
  obtain ⟨F,hF⟩ := exists_normalizing_plane_homeomorph Q
  let M := PlanarCell.map F Q
  have hM : M.boundary = frontier (planeRect (-1) 1 (-1) 1) := hF
  have huc : UniformContinuousOn F.symm M.closed :=
    M.closed_isCompact.uniformContinuousOn_of_continuous F.symm.continuous.continuousOn
  have hε₂ : 0 < ε/2 := by linarith
  obtain ⟨δ,hδ,hcontrol⟩ := (Metric.uniformContinuousOn_iff.mp huc) (ε/2) hε₂
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hscale : 0 < 2*Real.sqrt 2 := by positivity
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one
    (div_pos hδ hscale) (show (1/2 : ℝ) < 1 by norm_num)
  have hδn : Real.sqrt 2 * (2*(1/2 : ℝ)^n) < δ := by
    have hh := (lt_div_iff₀ hscale).mp hn
    nlinarith
  obtain ⟨T,hT⟩ := exists_rectangle_grid n M (by norm_num) (by norm_num) hM
  have hsmall : ∀ E ∈ T.leaves, ∀ x ∈ E.closed, ∀ y ∈ E.closed, dist x y < δ := by
    intro E he x hx y hy
    have hsize : RectangleSize E (2*(1/2 : ℝ)^n) (2*(1/2 : ℝ)^n) := by
      simpa only [show (1 : ℝ) - (-1) = 2 by norm_num] using hT E he
    have hb := rectangle_size_dist_le hsize hx hy
    exact lt_of_le_of_lt (by simpa only [max_self] using hb) hδn
  let Uraw := T.map F.symm
  have hraw : ∀ E ∈ Uraw.leaves, ∀ x ∈ E.closed, ∀ y ∈ E.closed, dist x y < ε/2 := by
    intro E he x hx y hy
    change E ∈ (T.map F.symm).leaves at he
    rw [PlanarRefinement.leaves_map] at he
    obtain ⟨D,hd,rfl⟩ := List.mem_map.mp he
    rw [PlanarCell.map_closed] at hx hy
    obtain ⟨x₀,hx₀,rfl⟩ := hx
    obtain ⟨y₀,hy₀,rfl⟩ := hy
    exact hcontrol x₀ (T.leaf_closed_subset hd hx₀) y₀
      (T.leaf_closed_subset hd hy₀) (hsmall D hd x₀ hx₀ y₀ hy₀)
  have hroot : PlanarCell.map F.symm M = Q := PlanarCell.map_symm F Q
  refine ⟨hroot ▸ Uraw,?_⟩
  intro E he
  have he' : E ∈ Uraw.leaves := by
    simpa only [PlanarRefinement.leaves_cast] using he
  have hpairs := hraw E he'
  refine ⟨lt_of_le_of_lt
    (Metric.diam_le_of_forall_dist_le hε₂.le (fun x hx y hy => (hpairs x hx y hy).le))
    (by linarith),?_⟩
  intro x hx y hy
  exact lt_trans (hpairs x hx y hy) (by linarith)

/-- Refine every current closed leaf, preserving every old cut and
the entire old boundary.  All new whole closed leaves satisfy the mesh. -/
theorem exists_compatible_closed_mesh {Q : PlanarCell} (T : PlanarRefinement Q)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ U : PlanarRefinement Q, PlanarRefinement.Extends T U ∧
      ∀ E ∈ U.leaves, Metric.diam E.closed < ε ∧
        ∀ x ∈ E.closed, ∀ y ∈ E.closed, dist x y < ε := by
  exact T.exists_graft_with_leaf_property
    (fun E => Metric.diam E.closed < ε ∧ ∀ x ∈ E.closed, ∀ y ∈ E.closed, dist x y < ε)
    (fun E _he => exists_closed_mesh E ε hε)

end RauzyN4.R148PlanarClosedMesh
