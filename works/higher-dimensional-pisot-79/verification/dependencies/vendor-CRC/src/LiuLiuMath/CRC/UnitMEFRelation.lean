import LiuLiuMath.CRC.UnitMEFTent

/-!
# The maximal equicontinuous relation on the unit suspension

Translate the constant-one tent to detect a chosen seam. Once the phases agree,
translate both points to the midpoint, where the extension of any base test
takes exactly its prescribed value. The reverse implication is restriction.
-/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.UnitMEF
open Suspension Set
local notation "I" => unitInterval

variable {X : Type*} [TopologicalSpace X] {Z : ℤ → X → X}

/-- A translated periodic tent has a zero precisely at the target fractional phase. -/
theorem phase_test (Z : ℤ → X → X) (s t : Phase) (x : X) :
    extend Z 1 (translate Z (-s.val) (slice Z t x)) = 0 ↔ t = s := by
  rw [translate_slice, line, extend_slice, ContinuousMap.one_apply, mul_one, tent_eq_zero]
  change Int.fract (t.val + -s.val) = 0 ↔ t = s
  rw [← sub_eq_add_neg, Int.fract_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    have he := Int.fract_eq_fract.mpr (show ∃ m : ℤ, t.val - s.val = m from ⟨n, hn.symm⟩)
    rw [Int.fract_eq_self.mpr t.property, Int.fract_eq_self.mpr s.property] at he
    exact Subtype.ext he
  · rintro rfl
    exact ⟨0, by simp⟩

/-- Reading an extended test at the midpoint recovers the underlying base value. -/
theorem test_at_mid (hZ : IsAction Z) (s : Phase) (x : X) (f : C(X, ℝ)) :
    extend Z f (translate Z (mid.val - s.val) (slice Z s x)) = f x := by
  rw [translate_slice, show s.val + (mid.val - s.val) = mid.val by linarith,
    line_phase hZ, extend_mid]

theorem mef_translate (hZ : IsAction Z) {p q : Susp Z}
    (h : MEF (translate Z) p q) (t : ℝ) :
    MEF (translate Z) (translate Z t p) (translate Z t q) :=
  mef_map (fun u => (flow hZ).continuous_toFun u) (translate_add hZ) h t

theorem mef_of_base (hZ : IsAction Z) {x y : X} (h : MEF Z x y) (s : Phase) :
    MEF (translate Z) (slice Z s x) (slice Z s y) := by
  intro f hf
  exact h _ (observable_restrict hZ hf s)

variable [CompactSpace X]

theorem phase_eq_of_mef (hZ : IsAction Z) {x y : X} {s t : Phase}
    (h : MEF (translate Z) (slice Z s x) (slice Z t y)) : s = t := by
  have ho : Observable Z 1 := by
    change Equicontinuous (fun _ : ℤ => fun _ : X => (1 : ℝ))
    exact equicontinuous_iff_continuous.mpr continuous_const
  have he := mef_translate hZ h (-s.val) _ (observable_extend hZ ho)
  exact ((phase_test Z s t y).mp (he.symm.trans ((phase_test Z s s x).mpr rfl))).symm

theorem base_mef_of_mef (hZ : IsAction Z) {x y : X} {s : Phase}
    (h : MEF (translate Z) (slice Z s x) (slice Z s y)) : MEF Z x y := by
  intro f hf
  have he := mef_translate hZ h (mid.val - s.val) _ (observable_extend hZ hf)
  rw [test_at_mid hZ, test_at_mid hZ] at he
  exact he

/-- Characterization for two half-open representatives. -/
theorem mef_slice_iff (hZ : IsAction Z) (x y : X) (s t : Phase) :
    MEF (translate Z) (slice Z s x) (slice Z t y) ↔ s = t ∧ MEF Z x y := by
  constructor
  · intro h
    obtain rfl := phase_eq_of_mef hZ h
    exact ⟨rfl, base_mef_of_mef hZ h⟩
  · rintro ⟨rfl, h⟩
    exact mef_of_base hZ h s

/-- The intrinsic relation on the actual suspension, at arbitrary quotient points. -/
theorem mef_iff (hZ : IsAction Z) (p q : Susp Z) :
    MEF (translate Z) p q ↔
      (normal Z p).2 = (normal Z q).2 ∧ MEF Z (normal Z p).1 (normal Z q).1 := by
  simpa only [slice_normal] using
    mef_slice_iff hZ (normal Z p).1 (normal Z q).1 (normal Z p).2 (normal Z q).2

/-- Formula including arbitrary positive and negative carries. -/
theorem mef_line_iff (hZ : IsAction Z) (x y : X) (u v : ℝ) :
    MEF (translate Z) (line Z x u) (line Z y v) ↔
      Int.fract u = Int.fract v ∧ MEF Z (Z ⌊u⌋ x) (Z ⌊v⌋ y) := by
  rw [mef_iff hZ, normal_line, normal_line]
  exact and_congr (show frac u = frac v ↔ Int.fract u = Int.fract v from
    ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩) Iff.rfl

/-- Closed-strip form, valid even if either representative is at the top endpoint. -/
theorem mef_arc_iff (hZ : IsAction Z) (x y : X) (s t : I) :
    MEF (translate Z) (arc (Z 1) (oneRoof X) x s) (arc (Z 1) (oneRoof X) y t) ↔
      Int.fract s.val = Int.fract t.val ∧ MEF Z (Z ⌊s.val⌋ x) (Z ⌊t.val⌋ y) := by
  rw [← line_arc hZ x s, ← line_arc hZ y t, mef_line_iff hZ]

end LiuLiuMath.CRC.UnitMEF
