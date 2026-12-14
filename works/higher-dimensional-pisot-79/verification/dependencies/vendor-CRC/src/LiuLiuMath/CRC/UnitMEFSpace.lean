import LiuLiuMath.CRC.SuspensionTopology
import Mathlib.Dynamics.Flow
import Mathlib.Tactic.Linarith
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Order.AtTopBotIxx

/-!
# Half-open coordinates for the unit suspension

The equivalence of types below picks representatives of the original seam quotient.
All continuity statements use the quotient topology. In particular we do not equip
the suspension with the product topology in half-open coordinates.
-/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.UnitMEF
open Suspension Set Topology
local notation "I" => unitInterval

variable {X : Type*} [TopologicalSpace X] (Z : ℤ → X → X)

/-- The action laws and continuity of all iterates. The inverse at time `n` is time `-n`. -/
structure IsAction : Prop where
  zero (x : X) : Z 0 x = x
  add (m n : ℤ) (x : X) : Z (m + n) x = Z m (Z n x)
  cont (n : ℤ) : Continuous (Z n)

/-- The underlying space is the given seam quotient. -/
abbrev Susp := Space (Z 1) (oneRoof X)

/-- The unique representative of a phase has height in `[0,1)`. -/
abbrev Phase := ↥(Ico (0 : ℝ) 1)

def closedPhase (s : Phase) : I := ⟨s.val, s.property.1, s.property.2.le⟩

def frac (u : ℝ) : Phase := ⟨Int.fract u, Int.fract_nonneg u, Int.fract_lt_one u⟩

@[simp] lemma frac_val (s : Phase) : frac s.val = s :=
  Subtype.ext (Int.fract_eq_self.mpr s.property)

/-- Inclusion at a specified half-open height. -/
def slice (s : Phase) (x : X) : Susp Z := arc (Z 1) (oneRoof X) x (closedPhase s)

theorem continuous_slice (s : Phase) : Continuous (slice Z s) :=
  (continuous_arc (Z 1) (oneRoof X)).comp (continuous_id.prodMk continuous_const)

private def reduceEnd (x : X) (s : I) : X × Phase :=
  if h : s.val < 1 then (x, ⟨s.val, s.property.1, h⟩)
  else (Z 1 x, ⟨0, le_rfl, zero_lt_one⟩)

omit [TopologicalSpace X] in
private lemma reduceEnd_seam (x : X) : reduceEnd Z x 1 = reduceEnd Z (Z 1 x) 0 := by
  simp [reduceEnd]

/-- Read the base and fractional phase, moving the upper endpoint across the seam. -/
def normal : Susp Z → X × Phase :=
  Quot.lift (fun p : Strip (oneRoof X) => reduceEnd Z p.val.1 (fraction p)) (by
    rintro _ _ ⟨x⟩
    rw [fraction_point, fraction_point]
    exact reduceEnd_seam Z x)

private lemma normal_arc (x : X) (s : I) :
    normal Z (arc (Z 1) (oneRoof X) x s) = reduceEnd Z x s := by
  change reduceEnd Z x (fraction (point (oneRoof X) x s)) = _
  rw [fraction_point]

@[simp] theorem normal_slice (s : Phase) (x : X) :
    normal Z (slice Z s x) = (x, s) := by
  rw [slice, normal_arc, reduceEnd, closedPhase, dite_eq_left s.property.2]

@[simp] theorem slice_normal (p : Susp Z) :
    slice Z (normal Z p).2 (normal Z p).1 = p := by
  obtain ⟨x,t,rfl,ht⟩ := half_open (Z 1) (oneRoof X) p
  rw [normal_arc, reduceEnd, dite_eq_left ht]
  rfl

/-- Set-theoretic normal form. -/
def normalEquiv : Susp Z ≃ X × Phase where
  toFun := normal Z
  invFun q := slice Z q.2 q.1
  left_inv := slice_normal Z
  right_inv q := normal_slice Z q.2 q.1

theorem halfOpen_bijective :
    Function.Bijective (fun q : X × Phase => slice Z q.2 q.1) :=
  (normalEquiv Z).symm.bijective

theorem slice_eq_slice_iff {s t : Phase} {x y : X} :
    slice Z s x = slice Z t y ↔ x = y ∧ s = t := by
  constructor
  · intro h
    have e := congrArg (normal Z) h
    rw [normal_slice, normal_slice] at e
    exact Prod.mk.inj e
  · rintro ⟨rfl,rfl⟩
    rfl

/-- The full closed strip parametrization is a quotient map. -/
theorem arc_quotient :
    IsQuotientMap (fun p : X × I => arc (Z 1) (oneRoof X) p.1 p.2) := by
  let f : Strip (oneRoof X) → X × I := fun p => (p.val.1, fraction p)
  have hf : Continuous f := (continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_fraction (oneRoof X))
  refine IsQuotientMap.of_comp hf (continuous_arc (Z 1) (oneRoof X)) ?_
  have he : (fun p : X × I => arc (Z 1) (oneRoof X) p.1 p.2) ∘ f =
      Quot.mk (Seam (Z 1) (oneRoof X)) := by
    funext p
    change Quot.mk _ (point (oneRoof X) p.val.1 (fraction p)) = _
    rw [point_fraction]
  rw [he]
  exact isQuotientMap_quot_mk

end LiuLiuMath.CRC.UnitMEF
