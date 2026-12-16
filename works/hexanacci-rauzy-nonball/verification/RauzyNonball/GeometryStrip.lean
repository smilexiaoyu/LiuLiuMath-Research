import RauzyNonball.GeometryPerron
import RauzyNonball.GeometryCubical

/-! The integer strip is a graph over its tail coordinates. Unit edges and all
their parent images satisfy the facet hinge bound. -/

namespace RauzyNonball.Geometry

open Finset
open scoped BigOperators

variable {p n : ℕ}

def tailHeight (r : ℝ) (u : Fin p → ℤ) : ℝ :=
  ∑ i, weight r i.succ * (u i:ℝ)

noncomputable def stripLift (r : ℝ) (u : Fin p → ℤ) : Fin (p+1) → ℤ :=
  Fin.cons (-⌊tailHeight r u⌋) u

theorem cornerHeight_head_tail {r : ℝ} (hroot : partialWeight r (p+1) = 1)
    (z : Fin (p+1) → ℤ) :
    cornerHeight r z = (z 0:ℝ) + tailHeight r (fun i => z i.succ) := by
  simp [cornerHeight,height, Fin.sum_univ_succ, weight_zero hroot, tailHeight]

@[simp] theorem lift_first (r : ℝ) (u : Fin p → ℤ) : stripLift r u 0 = -⌊tailHeight r u⌋ := rfl
@[simp] theorem lift_tail (r : ℝ) (u : Fin p → ℤ) (i : Fin p) :
    stripLift r u i.succ = u i := by simp [stripLift]

theorem stripLift_mem {r : ℝ} (hroot : partialWeight r (p+1) = 1) (u : Fin p → ℤ) :
    InStrip r (stripLift r u) := by
  rw [InStrip,cornerHeight_head_tail hroot]
  simp only [lift_first,lift_tail,Int.cast_neg]
  have h0 := Int.floor_le (tailHeight r u)
  have h1 := Int.lt_floor_add_one (tailHeight r u)
  exact ⟨by linarith, by linarith⟩

theorem stripLift_tail_eq {r : ℝ} (hroot : partialWeight r (p+1) = 1)
    (z : Fin (p+1) → ℤ) (hz : InStrip r z) : stripLift r (fun i => z i.succ) = z := by
  rw [InStrip, cornerHeight_head_tail hroot] at hz
  have he : ⌊tailHeight r (fun i => z i.succ)⌋ = -(z 0) :=
    Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hz.1], by push_cast; linarith [hz.2]⟩
  funext i
  refine Fin.cases ?_ (fun j => by simp) i
  simp [he]

noncomputable def stripLift_equiv {r : ℝ} (hroot : partialWeight r (p+1) = 1) :
    (Fin p → ℤ) ≃ {z : Fin (p+1) → ℤ // InStrip r z} where
  toFun u := ⟨stripLift r u,stripLift_mem hroot _⟩
  invFun z i := z.val i.succ
  left_inv u := funext (lift_tail r u)
  right_inv z := Subtype.ext (stripLift_tail_eq hroot _ z.property)

private theorem tailHeight_change (r : ℝ) {u v : Fin p → ℤ} (k : Fin p)
    (h : ∀ i, i ≠ k → u i = v i) :
    tailHeight r u - tailHeight r v = weight r k.succ * ((u k:ℝ)-(v k:ℝ)) := by
  unfold tailHeight
  rw [← sum_sub_distrib, Finset.sum_eq_single k]
  · ring
  · intro b _ hb
    simp [h b hb]
  · simp

/-- All the unit lattice edges in tail coordinates lift to pairs of strip
corners differing in at most two coordinates, each by at most one. -/
theorem nu_stripLift_unit {r : ℝ} (hr : 0 < r) (hroot : partialWeight r (p+1) = 1)
    {u v : Fin p → ℤ} (k : Fin p) (h : ∀ i, i ≠ k → u i = v i)
    (hk : |u k-v k| ≤ 1) : nu (stripLift r u - stripLift r v) ≤ 1 := by
  have hdiff := tailHeight_change r k h
  have hcoef := weight_le_one hr.le hroot k.succ
  have hnon := (weight_pos hr k.succ).le
  have hreal : |(u k:ℝ)-(v k:ℝ)| ≤ 1 := by exact_mod_cast hk
  have hs : |tailHeight r u-tailHeight r v| ≤ 1 := by
    rw [hdiff,abs_mul,abs_of_nonneg hnon]
    simpa using mul_le_mul hcoef hreal (abs_nonneg _) zero_le_one
  have hf (a b : ℝ) (hab : a ≤ b+1) : ⌊a⌋ ≤ ⌊b⌋+1 := by
    simpa using Int.floor_mono hab
  obtain ⟨hlo,hhi⟩ := abs_le.mp hs
  have ha := hf _ _ (show tailHeight r u ≤ tailHeight r v+1 by linarith)
  have hb := hf _ _ (show tailHeight r v ≤ tailHeight r u+1 by linarith)
  apply nu_le_one_of_two_coordinates (i := (0 : Fin (p+1))) (j := k.succ) (Fin.succ_ne_zero k).symm
  · intro j
    refine Fin.cases ?_ (fun l => ?_) j
    · simp
    · intro _ hl
      simp [h l (fun he => hl (congrArg Fin.succ he))]
  · simp only [Pi.sub_apply,lift_first]; rw [abs_le]; omega
  · simpa using hk

private theorem companion_sub_int (x y : Fin n → ℤ) : companion (x-y) = companion x-companion y := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ p =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [sum_sub_distrib]

theorem carry_parent_difference (r : ℝ) (x y : Fin n → ℤ) :
    carryStep (parent r x-parent r y) (parentDigit r x-parentDigit r y) = x-y := by
  unfold carryStep parent
  rw [sub_smul]
  have h (a b c d : Fin n → ℤ) : (a-b-(c-d))+(b-d) = a-c := by abel
  rw [h, ← companion_sub_int, invCompanion_companion]

theorem nu_parent_le {r : ℝ} (hr : 1/2 < r) {x y : Fin n → ℤ}
    (hx : InStrip r x) (hy : InStrip r y) : nu (parent r x - parent r y) ≤ nu (x-y) := by
  have ha := parentDigit_bounds hr hx
  have hb := parentDigit_bounds hr hy
  have h := nu_le_carryStep (parent r x-parent r y) (δ := parentDigit r x-parentDigit r y)
    (by omega) (by omega)
  rwa [carry_parent_difference] at h

/-- Propagated facet exclusion at every refinement depth. -/
theorem nu_ancestor_le {r : ℝ} (hr : 1/2 < r) (hroot : partialWeight r (p+1) = 1)
    {x y : Fin (p+1) → ℤ} (hx : InStrip r x) (hy : InStrip r y) (m : ℕ) :
    nu ((parent r)^[m] x - (parent r)^[m] y) ≤ nu (x-y) := by
  induction m generalizing x y with
  | zero => exact le_rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply]
    exact (ih (parent_mem_strip (by linarith) hroot _) (parent_mem_strip (by linarith) hroot _)).trans
      (nu_parent_le hr hx hy)

#print axioms stripLift_tail_eq
#print axioms nu_stripLift_unit
#print axioms nu_ancestor_le
end RauzyNonball.Geometry
