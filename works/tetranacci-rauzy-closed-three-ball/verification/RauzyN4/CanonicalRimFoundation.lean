import N4SurfacePort.ClassificationOfSurfaces.LeanEval.ChallengeDeps
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Logic.Relation

/-! A boundary-only gluing relation on the literal complex unit disk.
No closed-surface group theorem, triangulation, or ball conclusion is imported. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
namespace RauzyN4.CanonicalRim
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

abbrev Disk := Complex.ClosedUnitDisc
def BoundaryOnly (R : Disk → Disk → Prop) : Prop :=
  ∀ x y, R x y → ‖(x : ℂ)‖ = 1 ∧ ‖(y : ℂ)‖ = 1

variable (R : Disk → Disk → Prop) (hR : BoundaryOnly R)
abbrev Space := Quot R
def mk : C(Disk,Space R) := ⟨Quot.mk R,continuous_quot_mk⟩
def center : Space R := mk R ⟨0,by simp⟩

def radius : C(Space R,ℝ) := {
  toFun := Quot.lift (fun z : Disk => ‖(z : ℂ)‖)
    (fun x y h => (hR x y h).1.trans (hR x y h).2.symm)
  continuous_toFun := continuous_quot_lift _ continuous_subtype_val.norm }

@[simp] theorem radius_mk (z : Disk) : radius R hR (mk R z) = ‖(z : ℂ)‖ := rfl
theorem norm_le_one (z : Disk) : ‖(z : ℂ)‖ ≤ 1 := by
  simpa only [Metric.mem_closedBall,dist_zero_right] using z.property
theorem radius_nonneg (x : Space R) : 0 ≤ radius R hR x := by
  induction x using Quot.inductionOn with
  | _ z => exact norm_nonneg (z : ℂ)
theorem radius_le_one (x : Space R) : radius R hR x ≤ 1 := by
  induction x using Quot.inductionOn with
  | _ z => exact norm_le_one z

/-- An equivalence-class chain either changes nothing or stays on the rim. -/
theorem eqvGen_eq_or_boundary (hR : BoundaryOnly R) {x y : Disk} (h : Relation.EqvGen R x y) :
    x = y ∨ (‖(x : ℂ)‖ = 1 ∧ ‖(y : ℂ)‖ = 1) := by
  induction h with
  | rel x y h => exact Or.inr (hR x y h)
  | refl x => exact Or.inl rfl
  | symm x y h ih =>
    rcases ih with h | h
    · exact Or.inl h.symm
    · exact Or.inr ⟨h.2,h.1⟩
  | trans x y z hxy hyz ihxy ihyz =>
    rcases ihxy with hxy | hxy
    · subst y; exact ihyz
    · rcases ihyz with hyz | hyz
      · subst z; exact Or.inr hxy
      · exact Or.inr ⟨hxy.1,hyz.2⟩

theorem mk_eq_iff_of_lt (hR : BoundaryOnly R) {x y : Disk} (hx : ‖(x : ℂ)‖ < 1) :
    mk R x = mk R y ↔ x = y := by
  constructor
  · intro h
    rcases eqvGen_eq_or_boundary R hR (Quot.eqvGen_exact h) with he | hb
    · exact he
    · exact False.elim ((ne_of_lt hx) hb.1)
  · exact congrArg (mk R)

@[simp] theorem radius_center : radius R hR (center R) = 0 := by
  simp [center,mk,radius]
theorem radius_zero_iff (x : Space R) : radius R hR x = 0 ↔ x = center R := by
  induction x using Quot.inductionOn with
  | _ z =>
    constructor
    · intro h
      have hz : (z : ℂ) = 0 := norm_eq_zero.mp h
      apply congrArg (mk R)
      exact Subtype.ext hz
    · intro h
      rw [h,radius_center]

def outer : Set (Space R) := {x | 0 < radius R hR x}
def inner : Set (Space R) := {x | radius R hR x < 1}
def rim : Set (Space R) := {x | radius R hR x = 1}
abbrev RawOuter := {z : Disk // 0 < ‖(z : ℂ)‖}
abbrev RawInner := {z : Disk // ‖(z : ℂ)‖ < 1}

theorem outer_open : IsOpen (outer R hR) :=
  isOpen_lt continuous_const (radius R hR).continuous
theorem inner_open : IsOpen (inner R hR) :=
  isOpen_lt (radius R hR).continuous continuous_const
theorem outer_eq_puncture : outer R hR = {center R}ᶜ := by
  ext x
  change 0 < radius R hR x ↔ x ≠ center R
  constructor
  · intro hx he
    rw [he,radius_center] at hx
    exact lt_irrefl 0 hx
  · intro hx
    have hn : radius R hR x ≠ 0 := fun hz => hx ((radius_zero_iff R hR x).mp hz)
    exact lt_of_le_of_ne (radius_nonneg R hR x) (Ne.symm hn)

def rawOuterMap : C(RawOuter,↥(outer R hR)) :=
  ⟨fun z => ⟨mk R z.val,z.property⟩,
    ((mk R).continuous.comp continuous_subtype_val).subtype_mk _⟩
def rawInnerMap : C(RawInner,↥(inner R hR)) :=
  ⟨fun z => ⟨mk R z.val,z.property⟩,
    ((mk R).continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem rawOuter_quotient : IsQuotientMap (rawOuterMap R hR) :=
  isQuotientMap_quot_mk.restrictPreimage_isOpen (outer_open R hR)
theorem rawInner_quotient : IsQuotientMap (rawInnerMap R hR) :=
  isQuotientMap_quot_mk.restrictPreimage_isOpen (inner_open R hR)
theorem rawInner_injective : Function.Injective (rawInnerMap R hR) := by
  intro x y h
  apply Subtype.ext
  exact (mk_eq_iff_of_lt R hR x.property).mp (congrArg Subtype.val h)

def innerHomeomorph : RawInner ≃ₜ ↥(inner R hR) :=
  (isHomeomorph_iff_isQuotientMap_injective.mpr
    ⟨rawInner_quotient R hR,rawInner_injective R hR⟩).homeomorph (rawInnerMap R hR)

end RauzyN4.CanonicalRim
