import Mathlib.Data.Set.UnionLift
import Mathlib.Topology.LocallyFinite
import DifferentialGeometry.Topology.Homeomorph.SphereExtension

/-! Simultaneously attach any locally finite family of charted closed cells
to a closed lower skeleton. The boundary value on every point of every rim
is inherited. Only the specifically marked cell maps are inputs. -/

noncomputable section
open Set Metric DifferentialGeometry.Topology

namespace RauzyN4.R148AmbientCellAttachment

variable {X Y I V : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev Ball (V : Type*) [NormedAddCommGroup V] := closedBall (0 : V) 1
abbrev Rim (V : Type*) [NormedAddCommGroup V] := sphere (0 : V) 1

def includeRim (p : Rim V) : Ball V := ⟨p.val, sphere_subset_closedBall p.property⟩

/-- Both charts describe a *single* cell. Their equality identifies the
intrinsic boundary in the actual lower skeleton of this one space. -/
structure Layer (X I V : Type*) [TopologicalSpace X] [NormedAddCommGroup V] where
  lower : Set X
  cell : I → Set X
  lowerClosed : IsClosed lower
  cellClosed : ∀ i, IsClosed (cell i)
  locallyFinite : LocallyFinite cell
  covers : ∀ x : X, x ∈ lower ∨ ∃ i, x ∈ cell i
  meet : ∀ i j, i ≠ j → cell i ∩ cell j ⊆ lower
  chart : ∀ i, Ball V ≃ₜ cell i
  rim : ∀ i, Rim V ≃ₜ {x : lower // x.val ∈ cell i}
  chart_rim : ∀ i p, (chart i (includeRim p)).val = ((rim i p).val).val

variable (A : Layer X I V) (B : Layer Y I V)

private def part (k : Option I) : Set X :=
  Option.elim' A.lower A.cell k

private def value (e : A.lower → B.lower) (f : ∀ i, A.cell i → B.cell i) :
    ∀ k : Option I, part A k → Y
  | none, x => (e x).val
  | some i, x => (f i x).val

private theorem pasteDirection (e : A.lower → B.lower) (he : Continuous e)
    (f : ∀ i, A.cell i → B.cell i) (hf : ∀ i, Continuous (f i))
    (agree : ∀ i x (hx : x ∈ A.lower) (hi : x ∈ A.cell i),
      (f i ⟨x, hi⟩).val = (e ⟨x, hx⟩).val) :
    ∃ F : X → Y, Continuous F ∧ (∀ x : A.lower, F x.val = (e x).val) ∧
      ∀ i (x : A.cell i), F x.val = (f i x).val := by
  have cover : (⋃ k, part A k) = univ := by
    apply eq_univ_of_forall
    intro x
    rcases A.covers x with hx | ⟨i, hi⟩
    · exact mem_iUnion.mpr ⟨none, hx⟩
    · exact mem_iUnion.mpr ⟨some i, hi⟩
  have matchOn : ∀ k l x (hk : x ∈ part A k) (hl : x ∈ part A l),
      value A B e f k ⟨x, hk⟩ = value A B e f l ⟨x, hl⟩ := by
    intro k l x hk hl
    cases k with
    | none =>
      cases l with
      | none => rfl
      | some j => exact (agree j x hk hl).symm
    | some i =>
      cases l with
      | none => exact agree i x hl hk
      | some j =>
        by_cases hij : i = j
        · subst j
          rfl
        · have hx := A.meet i j hij ⟨hk, hl⟩
          exact (agree i x hx hk).trans (agree j x hx hl).symm
  let F := Set.liftCover (part A) (value A B e f) matchOn cover
  have eval (k : Option I) (x : part A k) : F x.val = value A B e f k x :=
    Set.liftCover_coe x
  have lf : LocallyFinite (part A) := A.locallyFinite.option_elim' A.lower
  have closed (k : Option I) : IsClosed (part A k) := by
    cases k with
    | none => exact A.lowerClosed
    | some i => exact A.cellClosed i
  refine ⟨F, lf.continuous cover closed ?_, eval none, fun i => eval (some i)⟩
  intro k
  apply continuousOn_iff_continuous_domRestrict.mpr
  have eqn : (part A k).domRestrict F = value A B e f k := funext (eval k)
  rw [eqn]
  cases k with
  | none => exact continuous_subtype_val.comp he
  | some i => exact continuous_subtype_val.comp (hf i)

/-- The cone of the inherited boundary map in the two intrinsic ball charts. -/
theorem extendOne (e : A.lower ≃ₜ B.lower) (i : I)
    (h : ∀ x : A.lower, x.val ∈ A.cell i ↔ (e x).val ∈ B.cell i) :
    ∃ f : A.cell i ≃ₜ B.cell i, ∀ x (hx : x ∈ A.lower) (hi : x ∈ A.cell i),
      (f ⟨x, hi⟩).val = (e ⟨x, hx⟩).val := by
  let er : {x : A.lower // x.val ∈ A.cell i} ≃ₜ {y : B.lower // y.val ∈ B.cell i} :=
    e.subtype h
  let u := ((A.rim i).trans er).trans (B.rim i).symm
  let f := ((A.chart i).symm.trans (closedBallHomeomorphExtension u)).trans (B.chart i)
  refine ⟨f, ?_⟩
  intro x hx hi
  let t : {z : A.lower // z.val ∈ A.cell i} := ⟨⟨x, hx⟩, hi⟩
  let p := (A.rim i).symm t
  have hp : A.rim i p = t := (A.rim i).apply_symm_apply t
  have hsrc : A.chart i (includeRim p) = ⟨x, hi⟩ := by
    apply Subtype.ext
    rw [A.chart_rim, hp]
  have hdst : B.rim i (u p) = er t := by
    change B.rim i ((B.rim i).symm (er (A.rim i p))) = er t
    rw [(B.rim i).apply_symm_apply, hp]
  calc
    (f ⟨x, hi⟩).val = (f (A.chart i (includeRim p))).val := by rw [hsrc]
    _ = (B.chart i (closedBallHomeomorphExtension u (includeRim p))).val := by
      change (B.chart i (closedBallHomeomorphExtension u
        ((A.chart i).symm (A.chart i (includeRim p))))).val = _
      rw [(A.chart i).symm_apply_apply]
    _ = (B.chart i (includeRim (u p))).val := congrArg
      (fun t : Ball V => (B.chart i t).val) (closedBallHomeomorphExtension_apply_sphere u p)
    _ = ((B.rim i (u p)).val).val := B.chart_rim i (u p)
    _ = (e ⟨x, hx⟩).val := congrArg (fun z : {w : B.lower // w.val ∈ B.cell i} =>
      z.val.val) hdst

/-- All unmarked cell maps are built by radial extension. Marked maps are
used pointwise, even on portions of their rims shared by several cells. -/
theorem extendLayer (e : A.lower ≃ₜ B.lower)
    (trace : ∀ i (x : A.lower), x.val ∈ A.cell i ↔ (e x).val ∈ B.cell i)
    (marked : Set I) (givenMap : ∀ i, i ∈ marked → A.cell i ≃ₜ B.cell i)
    (givenRim : ∀ i (hi : i ∈ marked) x (hx : x ∈ A.lower) (hc : x ∈ A.cell i),
      (givenMap i hi ⟨x, hc⟩).val = (e ⟨x, hx⟩).val) :
    ∃ H : X ≃ₜ Y, (∀ x : A.lower, H x.val = (e x).val) ∧
      (∀ i, H '' A.cell i = B.cell i) ∧
      ∀ i (hi : i ∈ marked) (x : A.cell i), H x.val = (givenMap i hi x).val := by
  classical
  let f (i : I) : A.cell i ≃ₜ B.cell i :=
    if hi : i ∈ marked then givenMap i hi else (extendOne A B e i (trace i)).choose
  have agree (i : I) (x : X) (hx : x ∈ A.lower) (hc : x ∈ A.cell i) :
      (f i ⟨x, hc⟩).val = (e ⟨x, hx⟩).val := by
    by_cases hi : i ∈ marked
    · simpa only [f, dif_pos hi] using givenRim i hi x hx hc
    · simpa only [f, dif_neg hi] using (extendOne A B e i (trace i)).choose_spec x hx hc
  have back (i : I) (y : Y) (hy : y ∈ B.lower) (hc : y ∈ B.cell i) :
      ((f i).symm ⟨y, hc⟩).val = (e.symm ⟨y, hy⟩).val := by
    let x := e.symm ⟨y, hy⟩
    have ex : e x = ⟨y, hy⟩ := e.apply_symm_apply _
    have hxi : x.val ∈ A.cell i := (trace i x).mpr (by rw [ex]; exact hc)
    have hfy : f i ⟨x.val, hxi⟩ = ⟨y, hc⟩ := by
      apply Subtype.ext
      exact (agree i x.val x.property hxi).trans (congrArg Subtype.val ex)
    have hback : (f i).symm ⟨y, hc⟩ = ⟨x.val, hxi⟩ := (f i).symm_apply_eq.mpr hfy.symm
    exact congrArg Subtype.val hback
  obtain ⟨F, hF, Flo, Fcell⟩ := pasteDirection A B e e.continuous
    (fun i => f i) (fun i => (f i).continuous) agree
  obtain ⟨G, hG, Glo, Gcell⟩ := pasteDirection B A e.symm e.symm.continuous
    (fun i => (f i).symm) (fun i => (f i).symm.continuous) back
  let H : X ≃ₜ Y := {
    toFun := F
    invFun := G
    left_inv := by
      intro x
      rcases A.covers x with hx | ⟨i, hx⟩
      · rw [Flo ⟨x, hx⟩, Glo]
        exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
      · rw [Fcell i ⟨x, hx⟩, Gcell]
        exact congrArg Subtype.val ((f i).symm_apply_apply ⟨x, hx⟩)
    right_inv := by
      intro y
      rcases B.covers y with hy | ⟨i, hy⟩
      · rw [Glo ⟨y, hy⟩, Flo]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
      · rw [Gcell i ⟨y, hy⟩, Fcell]
        exact congrArg Subtype.val ((f i).apply_symm_apply ⟨y, hy⟩)
    continuous_toFun := hF
    continuous_invFun := hG }
  refine ⟨H, Flo, ?_, ?_⟩
  · intro i
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change F x ∈ B.cell i
      rw [Fcell i ⟨x, hx⟩]
      exact (f i ⟨x, hx⟩).property
    · intro hy
      let x := (f i).symm ⟨y, hy⟩
      exact ⟨x.val, x.property, (Fcell i x).trans
        (congrArg Subtype.val ((f i).apply_symm_apply ⟨y, hy⟩))⟩
  · intro i hi x
    change F x.val = (givenMap i hi x).val
    simpa only [f, dif_pos hi] using Fcell i x

/-- For the next attachment, the trace condition follows just from the
marked lower closures on each rim, using surjectivity onto each of them. -/
theorem trace_of_closures {J : Type*} (e : A.lower ≃ₜ B.lower)
    (a : J → Set A.lower) (b : J → Set B.lower) (relation : I → J → Prop)
    (image : ∀ j, e '' a j = b j)
    (src : ∀ i (x : A.lower), x.val ∈ A.cell i ↔ ∃ j, relation i j ∧ x ∈ a j)
    (dst : ∀ i (y : B.lower), y.val ∈ B.cell i ↔ ∃ j, relation i j ∧ y ∈ b j) :
    ∀ i (x : A.lower), x.val ∈ A.cell i ↔ (e x).val ∈ B.cell i := by
  intro i x
  rw [src, dst]
  constructor
  · rintro ⟨j, hj, hx⟩
    exact ⟨j, hj, image j ▸ mem_image_of_mem e hx⟩
  · rintro ⟨j, hj, hx⟩
    rw [← image j] at hx
    obtain ⟨w, hw, he⟩ := hx
    exact ⟨j, hj, e.injective he ▸ hw⟩

end RauzyN4.R148AmbientCellAttachment
