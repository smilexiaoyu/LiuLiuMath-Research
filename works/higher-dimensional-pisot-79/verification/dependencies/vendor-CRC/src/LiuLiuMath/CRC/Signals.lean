import LiuLiuMath.CRC.Saturation
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Integer observations of translated tiles

An observation may contain both a spatial location and a colour. Only
its location is required to transform by addition of a real length.
-/

set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC
open AddMonoidAlgebra
variable {L T : Type*} [AddCommGroup L] [AddAction L T]

def translations (L T : Type*) [AddCommGroup L] [AddAction L T] :
    Multiplicative L →* Module.End ℤ (T → ℤ) where
  toFun v :=
    { toFun := fun f t => f ((-v.toAdd) +ᵥ t)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext f t
    change f ((-(0:L)) +ᵥ t) = f t
    rw [neg_zero, zero_vadd]
  map_mul' v w := by
    ext f t
    change f ((-(v.toAdd + w.toAdd)) +ᵥ t) = f ((-w.toAdd) +ᵥ ((-v.toAdd) +ᵥ t))
    rw [neg_add_rev, add_vadd]

scoped instance translatedFunctions : Module (Laurent L) (T → ℤ) :=
  Module.compHom (T → ℤ) (lift ℤ (Module.End ℤ (T → ℤ)) L (translations L T)).toRingHom

@[simp] theorem X_act (v : L) (f : T → ℤ) (t : T) :
    (X v • f) t = f ((-v) +ᵥ t) := by
  change (lift ℤ (Module.End ℤ (T → ℤ)) L (translations L T) (single v 1)) f t = _
  rw [lift_single, one_smul]
  rfl

lemma act_as_sum (a : Laurent L) (f : T → ℤ) (t : T) :
    (a • f) t = ∑ v ∈ a.coeff.support, a.coeff v * f ((-v) +ᵥ t) := by
  have hs : (∑ v ∈ a.coeff.support, single v (a.coeff v)) = a := sum_coeff_single a
  conv_lhs => rw [← hs]
  rw [Finset.sum_smul, Finset.sum_apply]
  refine Finset.sum_congr rfl ?_
  intro v _
  have h : single v (a.coeff v) = (a.coeff v : Laurent L) * X v := by
    rw [← smul_eq_mul, Int.cast_smul_eq_zsmul]
    change _ = a.coeff v • single v (1:ℤ)
    rw [smul_single, zsmul_eq_mul, Int.cast_id, mul_one]
  rw [h, mul_smul, Int.cast_smul_eq_zsmul, Pi.smul_apply, X_act, zsmul_eq_mul, Int.cast_id]

structure Axis (L T : Type*) [AddCommGroup L] [AddAction L T] where
  len : L →+ ℝ
  faithful : Function.Injective len
  time : T → ℝ
  move : ∀ (v : L) t, time (v +ᵥ t) = len v + time t
  unit : L
  pos : 0 < len unit
  point : T

namespace Axis
variable (D : Axis L T)

def Ends (x : T → ℤ) (k : ℤ) : Prop :=
  (∃ a : ℝ, ∀ t, D.time t < a → x t = 0) ∧
  (∃ b : ℝ, ∀ t, b ≤ D.time t → x t = k)

def atIndex (k : ℤ) : T := (k • D.unit) +ᵥ D.point

lemma time_index (k : ℤ) : D.time (D.atIndex k) = k * D.len D.unit + D.time D.point := by
  rw [atIndex, D.move, map_zsmul, zsmul_eq_mul]

theorem left {x : T → ℤ} {k : ℤ} (h : D.Ends x k) : ∃ j, x (D.atIndex j) = 0 := by
  obtain ⟨a, ha⟩ := h.1
  obtain ⟨j,hj⟩ := exists_int_lt ((a - D.time D.point) / D.len D.unit)
  refine ⟨j,ha _ ?_⟩
  rw [time_index]
  exact lt_sub_iff_add_lt.mp ((lt_div_iff₀ D.pos).mp hj)

theorem right {x : T → ℤ} {k : ℤ} (h : D.Ends x k) :
    ∃ j, ∀ i ≥ j, x (D.atIndex i) = k := by
  obtain ⟨a, ha⟩ := h.2
  obtain ⟨j,hj⟩ := exists_int_gt ((a - D.time D.point) / D.len D.unit)
  refine ⟨j,fun i hi => ha _ ?_⟩
  rw [time_index]
  exact (sub_lt_iff_lt_add.mp ((div_lt_iff₀ D.pos).mp
    (hj.trans_le (Int.cast_le.mpr hi)))).le

lemma unique {x : T → ℤ} {k l : ℤ} (hk : D.Ends x k) (hl : D.Ends x l) : k = l := by
  obtain ⟨a,ha⟩ := D.right hk
  obtain ⟨b,hb⟩ := D.right hl
  exact (ha (max a b) (le_max_left ..)).symm.trans (hb _ (le_max_right ..))

lemma ends_zero : D.Ends 0 0 := ⟨⟨0,fun _ _ => rfl⟩, ⟨0,fun _ _ => rfl⟩⟩

lemma ends_add {x y : T → ℤ} {k l : ℤ} (h : D.Ends x k) (g : D.Ends y l) :
    D.Ends (x+y) (k+l) := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h
  obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := g
  refine ⟨⟨min a c,?_⟩,⟨max b d,?_⟩⟩
  · intro t ht
    rw [Pi.add_apply, ha _ (lt_min_iff.mp ht).1, hc _ (lt_min_iff.mp ht).2, zero_add]
  · intro t ht
    rw [Pi.add_apply, hb _ (max_le_iff.mp ht).1, hd _ (max_le_iff.mp ht).2]

lemma ends_smul {x : T → ℤ} {k : ℤ} (h : D.Ends x k) (a : Laurent L) :
    D.Ends (a • x) (aug L a * k) := by
  induction a using laurent_induction with
  | monomial v =>
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h
    rw [aug_X, one_mul]
    refine ⟨⟨a - D.len (-v),?_⟩, ⟨b - D.len (-v),?_⟩⟩
    · intro t ht
      rw [X_act]
      exact ha _ (by rw [D.move]; linarith)
    · intro t ht
      rw [X_act]
      exact hb _ (by rw [D.move]; linarith)
  | add a b ha hb =>
    rw [map_add, add_smul, add_mul]
    exact D.ends_add ha hb
  | smul n a ha =>
    rw [map_zsmul, show n • aug L a = (n:ℤ) * aug L a by simp, mul_assoc,
      ← Int.cast_smul_eq_zsmul (Laurent L) n a, smul_eq_mul, mul_smul, Int.cast_smul_eq_zsmul]
    obtain ⟨⟨b,hb⟩,⟨c,hc⟩⟩ := ha
    refine ⟨⟨b,?_⟩,⟨c,?_⟩⟩
    · intro t ht
      rw [Pi.smul_apply, hb _ ht, smul_zero]
    · intro t ht
      rw [Pi.smul_apply, hc _ ht, zsmul_eq_mul, Int.cast_id]

/-- A finite translation mask cannot annihilate a nonzero left-bounded
integer observation. No finiteness of the set of real times is needed. -/
theorem signal_regular (a : Laurent L) (ha : a ≠ 0) (x : T → ℤ)
    (leftBound : ∃ b : ℝ, ∀ t, D.time t < b → x t = 0) (hz : a • x = 0) : x = 0 := by
  classical
  obtain ⟨b,hb⟩ := leftBound
  have hn : a.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr
    (fun h => ha (coeff_injective (h.trans coeff_zero.symm)))
  obtain ⟨v,hv,hmin⟩ := Finset.exists_min_image _ D.len hn
  let s := a.coeff.support.erase v
  have gap : ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ s, D.len v + δ ≤ D.len w := by
    by_cases hs : s.Nonempty
    · obtain ⟨w,hw,hw'⟩ := Finset.exists_min_image _ D.len hs
      have he := Finset.mem_erase.mp hw
      have hl := lt_of_le_of_ne (hmin _ he.2) (fun h => he.1 (D.faithful h.symm))
      exact ⟨D.len w-D.len v,sub_pos.mpr hl,fun z h => by
        rw [add_sub_cancel]; exact hw' z h⟩
    · exact ⟨1,one_pos,fun w hw => False.elim (hs ⟨w,hw⟩)⟩
  obtain ⟨δ,hδ,hgap⟩ := gap
  have vanish (n : ℕ) : ∀ t, D.time t < b + n • δ → x t = 0 := by
    induction n with
    | zero => simpa using hb
    | succ n ih =>
      intro t ht
      rw [succ_nsmul] at ht
      have ht' := congrFun hz (v +ᵥ t)
      rw [act_as_sum, ← Finset.add_sum_erase _ _ hv, Pi.zero_apply] at ht'
      have rem : ∑ w ∈ s, a.coeff w * x ((-w) +ᵥ v +ᵥ t) = 0 := by
        apply Finset.sum_eq_zero
        intro w hw
        rw [ih _ (by rw [D.move, D.move, map_neg]; linarith [hgap w hw]), mul_zero]
      rw [rem, add_zero, neg_vadd_vadd] at ht'
      exact (mul_eq_zero.mp ht').resolve_left (Finsupp.mem_support_iff.mp hv)
  ext t
  obtain ⟨n,hn⟩ := Archimedean.arch (D.time t - b) hδ
  exact vanish (n+1) t (by rw [succ_nsmul]; linarith)

end Axis
end LiuLiuMath.CRC
