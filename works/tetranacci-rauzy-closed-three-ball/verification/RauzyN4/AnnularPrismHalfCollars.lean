import RauzyN4.AnnularPrismClosedCut
import RauzyN4.TerminalCollarPrimitives
import Mathlib.Topology.Order.Real
import Mathlib.Order.Interval.Set.IsoIoo

/-!
Actual full-halfband collars in a genuine product neighborhood.
The two zero sections are the literal quarter and three-quarter
levels.  The two entire collar ranges are exactly the two open halves
(0, 1/2) and (1/2, 1), so their union omits just the actual middle core
inside the interior of the product neighborhood.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology

namespace RauzyN4.AnnularPrismHalfCollars

open AnnularPrismClosedCut

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

private def translation (a : ℝ) : ℝ ≃ₜ ℝ where
  toFun t := t + a
  invFun t := t - a
  left_inv := by intro t; dsimp; ring
  right_inv := by intro t; dsimp; ring
  continuous_toFun := continuous_id.add continuous_const
  continuous_invFun := continuous_id.sub continuous_const

private def rawParameter : ℝ ≃ₜ Ioo (-1 : ℝ) 1 :=
  (orderIsoIooNegOneOne ℝ).toHomeomorph

/-- Centering is explicit and does not unfold the irreducible real
open-interval order isomorphism. -/
private def centeredParameter : ℝ ≃ₜ Ioo (-1 : ℝ) 1 :=
  (translation (rawParameter.symm ⟨0, by norm_num⟩)).trans rawParameter

private theorem centeredParameter_zero : centeredParameter 0 = ⟨0, by norm_num⟩ := by
  change rawParameter (0 + rawParameter.symm ⟨0, by norm_num⟩) = _
  rw [zero_add, rawParameter.apply_symm_apply]

private theorem centeredParameter_strictMono : StrictMono centeredParameter := by
  intro a b hab
  change (orderIsoIooNegOneOne ℝ) (a + rawParameter.symm ⟨0, by norm_num⟩) <
    (orderIsoIooNegOneOne ℝ) (b + rawParameter.symm ⟨0, by norm_num⟩)
  apply (orderIsoIooNegOneOne ℝ).strictMono
  linarith

private theorem centeredParameter_nonpos (t : ℝ) :
    (centeredParameter t : ℝ) ≤ 0 ↔ t ≤ 0 := by
  constructor
  · intro ht
    by_contra h
    have hh := centeredParameter_strictMono (lt_of_not_ge h)
    rw [centeredParameter_zero] at hh
    exact (not_lt_of_ge ht) hh
  · intro ht
    have hh := centeredParameter_strictMono.monotone ht
    rwa [centeredParameter_zero] at hh

private theorem centeredParameter_nonneg (t : ℝ) :
    0 ≤ (centeredParameter t : ℝ) ↔ 0 ≤ t := by
  constructor
  · intro ht
    by_contra h
    have hh := centeredParameter_strictMono (lt_of_not_ge h)
    rw [centeredParameter_zero] at hh
    exact (not_lt_of_ge ht) hh
  · intro ht
    have hh := centeredParameter_strictMono.monotone ht
    rwa [centeredParameter_zero] at hh

private def reverseReal : ℝ ≃ₜ ℝ where
  toFun t := -t
  invFun t := -t
  left_inv := neg_neg
  right_inv := neg_neg
  continuous_toFun := continuous_neg
  continuous_invFun := continuous_neg

private def reflection : Bool → ℝ ≃ₜ ℝ
  | false => Homeomorph.refl ℝ
  | true => reverseReal

private theorem reflection_zero (i : Bool) : reflection i 0 = 0 := by
  cases i <;> simp [reflection, reverseReal]

private def affineParameter (k : ℝ) : ℝ ≃ₜ ℝ where
  toFun t := (t + k) / 4
  invFun t := 4 * t - k
  left_inv := by intro t; dsimp; ring
  right_inv := by intro t; dsimp; ring
  continuous_toFun := (continuous_id.add continuous_const).div_const 4
  continuous_invFun := (continuous_const.mul continuous_id).sub continuous_const

def lower : Bool → ℝ
  | false => 0
  | true => 1 / 2

def upper : Bool → ℝ
  | false => 1 / 2
  | true => 1

private def offset : Bool → ℝ
  | false => 1
  | true => 3

private def timeReal (i : Bool) (t : ℝ) : ℝ :=
  affineParameter (offset i) (centeredParameter (reflection i t) : ℝ)

private theorem timeReal_bounds (i : Bool) (t : ℝ) :
    lower i < timeReal i t ∧ timeReal i t < upper i := by
  have h := (centeredParameter (reflection i t)).property
  cases i <;> dsimp [lower, upper, timeReal, affineParameter, offset, reflection, reverseReal] at h ⊢ <;>
    constructor <;> linarith [h.1, h.2]

private theorem timeReal_unit (i : Bool) (t : ℝ) : timeReal i t ∈ Icc (0 : ℝ) 1 := by
  have h := timeReal_bounds i t
  cases i with
  | false =>
      exact ⟨h.1.le, h.2.le.trans (by norm_num [upper])⟩
  | true =>
      exact ⟨(show (0 : ℝ) ≤ lower true by norm_num [lower]).trans h.1.le, h.2.le⟩

def time (i : Bool) (t : ℝ) : unitInterval := ⟨timeReal i t, timeReal_unit i t⟩

def seamTime (i : Bool) : unitInterval :=
  ⟨offset i / 4, by cases i <;> norm_num [offset]⟩

@[simp] theorem time_zero (i : Bool) : time i 0 = seamTime i := by
  apply Subtype.ext
  change ((centeredParameter (reflection i 0) : ℝ) + offset i) / 4 = offset i / 4
  rw [reflection_zero, centeredParameter_zero]
  simp

@[simp] theorem seamTime_false : seamTime false = ⟨(1 / 4 : ℝ), by norm_num⟩ := rfl
@[simp] theorem seamTime_true : seamTime true = ⟨(3 / 4 : ℝ), by norm_num⟩ := rfl

theorem time_bounds (i : Bool) (t : ℝ) :
    lower i < (time i t : ℝ) ∧ (time i t : ℝ) < upper i :=
  timeReal_bounds i t

theorem exists_time_of_mem (i : Bool) (t : unitInterval)
    (ht : lower i < (t : ℝ) ∧ (t : ℝ) < upper i) : ∃ r : ℝ, time i r = t := by
  let z : Ioo (-1 : ℝ) 1 := ⟨4 * (t : ℝ) - offset i, by
    cases i <;> dsimp [lower, upper, offset] at ht ⊢ <;>
      constructor <;> linarith [ht.1, ht.2]⟩
  refine ⟨(reflection i).symm (centeredParameter.symm z), ?_⟩
  apply Subtype.ext
  change ((centeredParameter (reflection i ((reflection i).symm
    (centeredParameter.symm z))) : ℝ) + offset i) / 4 = (t : ℝ)
  rw [(reflection i).apply_symm_apply, centeredParameter.apply_symm_apply]
  change ((4 * (t : ℝ) - offset i) + offset i) / 4 = (t : ℝ)
  ring

theorem time_outer_iff (i : Bool) (r : ℝ) :
    (time i r : ℝ) ≤ 1 / 4 ∨ 3 / 4 ≤ (time i r : ℝ) ↔ r ≤ 0 := by
  have hb := time_bounds i r
  cases i with
  | false =>
      change ((centeredParameter r : ℝ) + 1) / 4 ≤ 1 / 4 ∨
        3 / 4 ≤ ((centeredParameter r : ℝ) + 1) / 4 ↔ r ≤ 0
      constructor
      · intro h
        apply (centeredParameter_nonpos r).mp
        rcases h with h | h
        · linarith
        · have hb' := hb.2
          change ((centeredParameter r : ℝ) + 1) / 4 < 1 / 2 at hb'
          linarith
      · intro h
        left
        have ht := (centeredParameter_nonpos r).mpr h
        linarith
  | true =>
      change ((centeredParameter (-r) : ℝ) + 3) / 4 ≤ 1 / 4 ∨
        3 / 4 ≤ ((centeredParameter (-r) : ℝ) + 3) / 4 ↔ r ≤ 0
      constructor
      · intro h
        have ht : 0 ≤ (centeredParameter (-r) : ℝ) := by
          rcases h with h | h
          · have hb' := hb.1
            change (1 / 2 : ℝ) < ((centeredParameter (-r) : ℝ) + 3) / 4 at hb'
            linarith
          · linarith
        have hr := (centeredParameter_nonneg (-r)).mp ht
        linarith
      · intro h
        right
        have ht := (centeredParameter_nonneg (-r)).mpr (by linarith : 0 ≤ -r)
        linarith

theorem time_middle_closed_iff (i : Bool) (r : ℝ) :
    1 / 4 ≤ (time i r : ℝ) ∧ (time i r : ℝ) ≤ 3 / 4 ↔ 0 ≤ r := by
  have hb := time_bounds i r
  cases i with
  | false =>
      change 1 / 4 ≤ ((centeredParameter r : ℝ) + 1) / 4 ∧
        ((centeredParameter r : ℝ) + 1) / 4 ≤ 3 / 4 ↔ 0 ≤ r
      constructor
      · intro h
        apply (centeredParameter_nonneg r).mp
        linarith [h.1]
      · intro h
        have ht := (centeredParameter_nonneg r).mpr h
        have hb' := hb.2
        change ((centeredParameter r : ℝ) + 1) / 4 < 1 / 2 at hb'
        constructor <;> linarith
  | true =>
      change 1 / 4 ≤ ((centeredParameter (-r) : ℝ) + 3) / 4 ∧
        ((centeredParameter (-r) : ℝ) + 3) / 4 ≤ 3 / 4 ↔ 0 ≤ r
      constructor
      · intro h
        have ht : (centeredParameter (-r) : ℝ) ≤ 0 := by linarith [h.2]
        have hr := (centeredParameter_nonpos (-r)).mp ht
        linarith
      · intro h
        have ht := (centeredParameter_nonpos (-r)).mpr (by linarith : -r ≤ 0)
        have hb' := hb.1
        change (1 / 2 : ℝ) < ((centeredParameter (-r) : ℝ) + 3) / 4 at hb'
        constructor <;> linarith

private theorem isEmbedding_time (i : Bool) : IsEmbedding (time i) := by
  have hreal : IsEmbedding (timeReal i) :=
    (affineParameter (offset i)).isEmbedding.comp
      (IsEmbedding.subtypeVal.comp
        (centeredParameter.isEmbedding.comp (reflection i).isEmbedding))
  exact hreal.codRestrict (Icc (0 : ℝ) 1) (timeReal_unit i)

variable {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
  {W : Set X} (e : (A × unitInterval) ≃ₜ W)

/-- The actual two specified level embeddings. -/
def seam (p : Bool × A) : X := (e (p.2, seamTime p.1) : X)

/-- A single entire halfband, parameterized by a real collar coordinate. -/
def branch (i : Bool) (p : A × ℝ) : X := (e (p.1, time i p.2) : X)

theorem range_branch (i : Bool) : range (branch e i) = band e (lower i) (upper i) := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨(p.1, time i p.2), time_bounds i p.2, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨r, hr⟩ := exists_time_of_mem i p.2 hp
    refine ⟨(p.1, r), ?_⟩
    change (e (p.1, time i r) : X) = (e p : X)
    rw [hr]

theorem isEmbedding_branch (i : Bool) : IsEmbedding (branch e i) :=
  IsEmbedding.subtypeVal.comp
    (e.isEmbedding.comp (IsEmbedding.id.prodMap (isEmbedding_time i)))

variable [CompactSpace A] [T2Space X]
  {C : Set X} (hC : IsClosed C) (hcover : C ∪ W = univ)
  (hends : ∀ p : A × unitInterval, (e p : X) ∈ C ↔ p.2 = 0 ∨ p.2 = 1)

include hC hcover hends in
theorem isOpenEmbedding_branch (i : Bool) : IsOpenEmbedding (branch e i) := by
  refine ⟨isEmbedding_branch e i, ?_⟩
  rw [range_branch]
  exact isOpen_band e hC hcover hends
    (by cases i <;> norm_num [lower]) (by cases i <;> norm_num [upper])

private def joinedBranches (p : Bool × (A × ℝ)) : X := branch e p.1 p.2

include hC hcover hends in
private theorem isOpenEmbedding_joinedBranches : IsOpenEmbedding (joinedBranches e) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact continuous_prod_of_discrete_left.mpr
      (fun i => (isOpenEmbedding_branch e hC hcover hends i).continuous)
  · rintro ⟨i, p⟩ ⟨j, q⟩ hpq
    have heq : (p.1, time i p.2) = (q.1, time j q.2) :=
      e.injective (Subtype.ext hpq)
    cases i <;> cases j
    · exact Prod.ext rfl ((isOpenEmbedding_branch e hC hcover hends false).injective hpq)
    · have ht := congrArg (fun z : A × unitInterval => (z.2 : ℝ)) heq
      have hp := (time_bounds false p.2).2
      have hq := (time_bounds true q.2).1
      dsimp [upper, lower] at hp hq
      exact False.elim (by linarith)
    · have ht := congrArg (fun z : A × unitInterval => (z.2 : ℝ)) heq
      have hp := (time_bounds true p.2).1
      have hq := (time_bounds false q.2).2
      dsimp [upper, lower] at hp hq
      exact False.elim (by linarith)
    · exact Prod.ext rfl ((isOpenEmbedding_branch e hC hcover hends true).injective hpq)
  · exact isOpenMap_prod_of_discrete_left.mpr
      (fun i => (isOpenEmbedding_branch e hC hcover hends i).isOpenMap)

include hC hcover hends in
/-- The actual full-halfband collar.  Its definition never shrinks the
chosen halfbands, which is essential for the exact cut-open complement. -/
def collar : ThreeManifold.TwoSidedCollar (seam e) :=
  ⟨fun p => branch e p.1.1 (p.1.2, p.2),
    (isOpenEmbedding_joinedBranches e hC hcover hends).comp
      (Homeomorph.prodAssoc Bool A ℝ).isOpenEmbedding,
    by
      rintro ⟨i, a⟩
      change (e (a, time i 0) : X) = (e (a, seamTime i) : X)
      rw [time_zero]⟩

@[simp] theorem collar_apply (i : Bool) (a : A) (r : ℝ) :
    (collar e hC hcover hends).toFun ((i, a), r) = (e (a, time i r) : X) := rfl

/-- Both actual branches point out of the same closed cut-side set:
negative collar time is on the outer remainder, on either seam. -/
theorem collar_mem_outer_iff (p : (Bool × A) × ℝ) :
    (collar e hC hcover hends).toFun p ∈ (band e (1 / 4) (3 / 4))ᶜ ↔ p.2 ≤ 0 := by
  change ¬ ((e (p.1.2, time p.1.1 p.2) : X) ∈ band e (1 / 4) (3 / 4)) ↔ _
  rw [mem_band]
  have hnot : (¬ ((1 / 4 : ℝ) < (time p.1.1 p.2 : ℝ) ∧
      (time p.1.1 p.2 : ℝ) < 3 / 4)) ↔
      (time p.1.1 p.2 : ℝ) ≤ 1 / 4 ∨ 3 / 4 ≤ (time p.1.1 p.2 : ℝ) := by
    simp only [not_and_or, not_lt]
  exact hnot.trans (time_outer_iff p.1.1 p.2)

theorem collar_mem_middle_iff (p : (Bool × A) × ℝ) :
    (collar e hC hcover hends).toFun p ∈ closedBand e (1 / 4) (3 / 4) ↔ 0 ≤ p.2 := by
  change (e (p.1.2, time p.1.1 p.2) : X) ∈ closedBand e (1 / 4) (3 / 4) ↔ _
  rw [mem_closedBand]
  exact time_middle_closed_iff p.1.1 p.2

/-- Each Boolean component has exactly its prescribed entire open half. -/
theorem collar_branch_range (i : Bool) :
    range (fun p : A × ℝ => (collar e hC hcover hends).toFun ((i, p.1), p.2)) =
      band e (lower i) (upper i) := range_branch e i

theorem collar_range : (collar e hC hcover hends).range =
    band e 0 (1 / 2) ∪ band e (1 / 2) 1 := by
  change range (fun p : (Bool × A) × ℝ => branch e p.1.1 (p.1.2, p.2)) = _
  ext x
  constructor
  · rintro ⟨⟨⟨i, a⟩, r⟩, rfl⟩
    cases i with
    | false => exact Or.inl ((range_branch e false).subset ⟨(a, r), rfl⟩)
    | true => exact Or.inr ((range_branch e true).subset ⟨(a, r), rfl⟩)
  · rintro (hx | hx)
    · obtain ⟨⟨a, r⟩, hr⟩ := (range_branch e false).symm.subset hx
      exact ⟨((false, a), r), hr⟩
    · obtain ⟨⟨a, r⟩, hr⟩ := (range_branch e true).symm.subset hx
      exact ⟨((true, a), r), hr⟩

/-- The zero-section image is the literal union of the two inner cut levels. -/
theorem seam_range : range (seam e) = level e (1 / 4) ∪ level e (3 / 4) := by
  ext x
  constructor
  · rintro ⟨⟨i, a⟩, rfl⟩
    cases i with
    | false => exact Or.inl ⟨(a, seamTime false), rfl, rfl⟩
    | true => exact Or.inr ⟨(a, seamTime true), rfl, rfl⟩
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · refine ⟨(false, p.1), ?_⟩
      apply congrArg Subtype.val
      apply congrArg e
      exact Prod.ext rfl (Subtype.ext hp.symm)
    · refine ⟨(true, p.1), ?_⟩
      apply congrArg Subtype.val
      apply congrArg e
      exact Prod.ext rfl (Subtype.ext hp.symm)

end RauzyN4.AnnularPrismHalfCollars
