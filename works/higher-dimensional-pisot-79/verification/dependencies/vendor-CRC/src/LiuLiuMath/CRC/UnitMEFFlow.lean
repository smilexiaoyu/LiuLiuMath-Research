import LiuLiuMath.CRC.UnitMEFSpace

/-!
# Real translation on the unit suspension

First extend the arc over the whole line by the integer action. On each
closed unit interval the formula uses a single continuous iterate, including
the right endpoint by the seam. The locally finite closed cover gives joint
continuity, which descends with the time parameter.
-/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.UnitMEF
open Suspension Set Topology Filter
local notation "I" => unitInterval

variable {X : Type*} [TopologicalSpace X] (Z : ℤ → X → X)

/-- Extend an arc to every real height, carrying the integral part to the base. -/
def line (x : X) (u : ℝ) : Susp Z := slice Z (frac u) (Z ⌊u⌋ x)

/-- Translation defined directly on the seam quotient by floor and fractional part. -/
def translate (t : ℝ) (p : Susp Z) : Susp Z :=
  line Z (normal Z p).1 ((normal Z p).2.val + t)

@[simp] theorem normal_line (x : X) (u : ℝ) :
    normal Z (line Z x u) = (Z ⌊u⌋ x, frac u) :=
  normal_slice Z _ _

theorem translate_slice (t : ℝ) (s : Phase) (x : X) :
    translate Z t (slice Z s x) = line Z x (s.val + t) := by
  rw [translate, normal_slice]

theorem normal_translate (t : ℝ) (p : Susp Z) :
    normal Z (translate Z t p) =
      (Z ⌊(normal Z p).2.val + t⌋ (normal Z p).1, frac ((normal Z p).2.val + t)) :=
  normal_line Z _ _

variable {Z} (hZ : IsAction Z)

/-- Bundling the given action also exhibits each iterate as a homeomorphism. -/
def IsAction.toFlow : Flow ℤ X where
  toFun := Z
  cont' := continuous_prod_of_discrete_left.mpr hZ.cont
  map_add' := hZ.add
  map_zero' := hZ.zero

include hZ

theorem line_add_int (x : X) (u : ℝ) (n : ℤ) :
    line Z x (u + n) = line Z (Z n x) u := by
  have hf : frac (u + n) = frac u := Subtype.ext (Int.fract_add_intCast u n)
  rw [line, hf, Int.floor_add_intCast, hZ.add, line]

theorem line_phase (x : X) (s : Phase) : line Z x s.val = slice Z s x := by
  rw [line, frac_val, Int.floor_eq_zero_iff.mpr s.property, hZ.zero]

theorem line_arc (x : X) (s : I) : line Z x s.val = arc (Z 1) (oneRoof X) x s := by
  rcases s.property.2.eq_or_lt with h | h
  · have hs : s = 1 := Subtype.ext h
    rw [hs, seam]
    change line Z x 1 = arc (Z 1) (oneRoof X) (Z 1 x) 0
    rw [show (1 : ℝ) = 0 + ((1 : ℤ) : ℝ) by simp, line_add_int hZ]
    exact line_phase hZ _ ⟨0, le_rfl, zero_lt_one⟩
  · exact line_phase hZ _ ⟨s.val, s.property.1, h⟩

theorem translate_line (t : ℝ) (x : X) (u : ℝ) :
    translate Z t (line Z x u) = line Z x (u + t) := by
  rw [translate, normal_line]
  change line Z (Z ⌊u⌋ x) (Int.fract u + t) = _
  rw [← line_add_int hZ, add_right_comm, Int.fract_add_floor]

theorem translate_arc (t : ℝ) (x : X) (s : I) :
    translate Z t (arc (Z 1) (oneRoof X) x s) = line Z x (s.val + t) := by
  rw [← line_arc hZ, translate_line hZ]

theorem translate_int_arc (n : ℤ) (x : X) (s : I) :
    translate Z n (arc (Z 1) (oneRoof X) x s) = arc (Z 1) (oneRoof X) (Z n x) s := by
  rw [translate_arc hZ, line_add_int hZ, line_arc hZ]

theorem translate_int_slice (n : ℤ) (s : Phase) (x : X) :
    translate Z n (slice Z s x) = slice Z s (Z n x) :=
  translate_int_arc hZ n x _

theorem translate_zero (p : Susp Z) : translate Z 0 p = p := by
  rw [translate, add_zero, line_phase hZ, slice_normal]

theorem translate_add (a b : ℝ) (p : Susp Z) :
    translate Z (a + b) p = translate Z a (translate Z b p) := by
  change _ = translate Z a (line Z (normal Z p).1 ((normal Z p).2.val + b))
  rw [translate_line hZ, translate, add_assoc, add_comm b a]

/-- At either end of a closed cell we may still use the same integer carry. -/
theorem line_cell (n : ℤ) (x : X) (u : ℝ) (hu : u ∈ Icc (n : ℝ) (n + 1)) :
    line Z x u = arc (Z 1) (oneRoof X) (Z n x)
      ⟨u - n, sub_nonneg.mpr hu.1, sub_le_iff_le_add'.mpr hu.2⟩ := by
  rw [← line_arc hZ]
  change _ = line Z (Z n x) (u - n)
  rw [← line_add_int hZ, sub_add_cancel]

theorem continuous_line : Continuous (fun p : X × ℝ => line Z p.1 p.2) := by
  let cells : ℤ → Set ℝ := fun n => Icc (n : ℝ) (n + 1)
  have hbot : Tendsto (fun n : ℤ => (n : ℝ)) atBot atBot :=
    tendsto_intCast_atBot_iff.mpr tendsto_id
  have hlf : LocallyFinite cells := locallyFinite_Icc_of_tendsto
    tendsto_intCast_atTop_atTop (tendsto_atBot_add_const_right _ 1 hbot)
  have hl : LocallyFinite (fun n => (Prod.snd : X × ℝ → ℝ) ⁻¹' cells n) :=
    hlf.preimage_continuous continuous_snd
  refine hl.continuous ?_ (fun _ => isClosed_Icc.preimage continuous_snd) ?_
  · apply eq_univ_of_forall
    intro p
    exact mem_iUnion.mpr ⟨⌊p.2⌋, Int.floor_le p.2, (Int.lt_floor_add_one p.2).le⟩
  · intro n
    rw [continuousOn_iff_continuous_domRestrict]
    let D := (Prod.snd : X × ℝ → ℝ) ⁻¹' cells n
    let s : D → I := fun p => ⟨p.val.2 - n, sub_nonneg.mpr p.property.1,
      sub_le_iff_le_add'.mpr p.property.2⟩
    have hs : Continuous s := ((continuous_snd.comp continuous_subtype_val).sub
      continuous_const).subtype_mk _
    have hc : Continuous (fun p : D => arc (Z 1) (oneRoof X) (Z n p.val.1) (s p)) :=
      (continuous_arc (Z 1) (oneRoof X)).comp
        (((hZ.cont n).comp (continuous_fst.comp continuous_subtype_val)).prodMk hs)
    exact hc.congr fun p => (line_cell hZ n p.val.1 p.val.2 p.property).symm

theorem continuous_translate :
    Continuous (fun p : ℝ × Susp Z => translate Z p.1 p.2) := by
  refine (arc_quotient Z).continuous_lift_prod_right
    (g := fun p : ℝ × Susp Z => translate Z p.1 p.2) ?_
  have hc : Continuous (fun p : ℝ × (X × I) => (p.2.1, p.2.2.val + p.1)) := by
    fun_prop
  exact ((continuous_line hZ).comp hc).congr fun p =>
    (translate_arc hZ p.1 p.2.1 p.2.2).symm

/-- The genuine real flow, with the quotient topology on its state space. -/
def flow : Flow ℝ (Susp Z) where
  toFun := translate Z
  cont' := continuous_translate hZ
  map_add' := translate_add hZ
  map_zero' := translate_zero hZ

theorem translate_bijective (t : ℝ) : Function.Bijective (translate Z t) :=
  ((flow hZ).toHomeomorph t).bijective

theorem translate_surjective (t : ℝ) : Function.Surjective (translate Z t) :=
  (translate_bijective hZ t).2

end LiuLiuMath.CRC.UnitMEF
