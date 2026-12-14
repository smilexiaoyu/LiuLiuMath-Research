import LiuLiuMath.CRC.VFlowCuts

/-!
# The physical line through a symbolic origin

Choose the half-open representative for each time. Moving the base through
an integer number of symbols exactly subtracts the corresponding cut time.
The seam relation then gives a formula on each *closed* cell.
-/

noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.RealSubstitution.VFlow
open Suspension Set

variable {A : Type} (S : RealSubstitution A)

theorem cut_one (x : Subshift S.σ) : cut S x 1 = S.ℓ (x.val 0) := by
  simpa only [zero_add, cut_zero] using cut_succ S x 0

/-- Closed cells meet at the common physical endpoint of consecutive strips. -/
def cell (n : ℤ) : Set (Subshift S.σ × ℝ) :=
  {p | cut S p.1 n ≤ p.2 ∧ p.2 ≤ cut S p.1 (n + 1)}

variable [TopologicalSpace A] [DiscreteTopology A]

/-- Coordinates in the strip based at the `n`th translate. -/
def stripAt (x : Subshift S.σ) (u : ℝ) (n : ℤ) (h : (x, u) ∈ cell S n) :
    Strip S.physicalRoof :=
  ⟨(translate x n, u - cut S x n), sub_nonneg.mpr h.1, by
    change u - cut S x n ≤ S.ℓ ((translate x n).val 0)
    rw [translate_at_zero, sub_le_iff_le_add', ← cut_succ]
    exact h.2⟩

variable [Finite A]

/-- The representative at a physical time, choosing the lower endpoint at ties. -/
def locate (x : Subshift S.σ) (u : ℝ) : Strip S.physicalRoof :=
  stripAt S x u (exists_cell S x u).choose
    ⟨(exists_cell S x u).choose_spec.1, (exists_cell S x u).choose_spec.2.le⟩

theorem locate_val (x : Subshift S.σ) (u : ℝ) (n : ℤ)
    (hl : cut S x n ≤ u) (hr : u < cut S x (n + 1)) :
    (locate S x u).val = (translate x n, u - cut S x n) := by
  let k := (exists_cell S x u).choose
  have hk : cut S x k ≤ u ∧ u < cut S x (k + 1) := (exists_cell S x u).choose_spec
  have le₁ := (cut_strictMono S x).lt_iff_lt.mp (hk.1.trans_lt hr)
  have le₂ := (cut_strictMono S x).lt_iff_lt.mp (hl.trans_lt hk.2)
  change (translate x k, u - cut S x k) = _
  rw [show k = n by omega]

/-- Extension of a single arc to arbitrary signed physical time. -/
def line (x : Subshift S.σ) (u : ℝ) : S.hull :=
  Quot.mk _ (locate S x u)

theorem line_cut_add (x : Subshift S.σ) (m : ℤ) (u : ℝ) :
    line S x (cut S x m + u) = line S (translate x m) u := by
  obtain ⟨n, hl, hr⟩ := exists_cell S (translate x m) u
  have hl' : cut S x (m + n) ≤ cut S x m + u := by
    rw [cut_add]
    exact add_le_add_right hl _
  have hr' : cut S x m + u < cut S x (m + n + 1) := by
    rw [add_assoc, cut_add]
    exact add_lt_add_right hr _
  apply congrArg (Quot.mk (Seam (symbolic S.σ).shift S.physicalRoof))
  apply Subtype.ext
  rw [locate_val S x _ _ hl' hr', locate_val S _ _ _ hl hr, translate_add, cut_add,
    add_sub_add_left_eq_sub]

theorem line_shift (x : Subshift S.σ) (u : ℝ) :
    line S x (S.ℓ (x.val 0) + u) = line S ((symbolic S.σ).shift x) u := by
  rw [← cut_one, line_cut_add]
  rfl

theorem line_arc (x : Subshift S.σ) (t : unitInterval) :
    line S x (t.val * S.ℓ (x.val 0)) =
      arc (symbolic S.σ).shift S.physicalRoof x t := by
  have interior (y : Subshift S.σ) (s : unitInterval) (hs : s.val < 1) :
      line S y (s.val * S.ℓ (y.val 0)) =
        arc (symbolic S.σ).shift S.physicalRoof y s := by
    have hl : cut S y 0 ≤ s.val * S.ℓ (y.val 0) := by
      rw [cut_zero]
      exact mul_nonneg s.property.1 (S.pos _).le
    have hr : s.val * S.ℓ (y.val 0) < cut S y (0 + 1) := by
      rw [zero_add, cut_one]
      exact mul_lt_of_lt_one_left (S.pos _) hs
    apply congrArg (Quot.mk (Seam (symbolic S.σ).shift S.physicalRoof))
    apply Subtype.ext
    rw [locate_val S y _ _ hl hr, translate_zero, cut_zero, sub_zero]
    rfl
  rcases t.property.2.eq_or_lt with h | h
  · rw [show t = 1 from Subtype.ext h, seam]
    change line S x (1 * S.ℓ (x.val 0)) = _
    rw [one_mul, ← add_zero (S.ℓ _), line_shift]
    simpa using interior ((symbolic S.σ).shift x) 0 zero_lt_one
  · exact interior x t h

theorem line_strip (p : Strip S.physicalRoof) :
    line S p.val.1 p.val.2 = Quot.mk (Seam (symbolic S.σ).shift S.physicalRoof) p := by
  have h := line_arc S p.val.1 (fraction p)
  have e : (fraction p).val * S.ℓ (p.val.1.val 0) = p.val.2 :=
    div_mul_cancel₀ _ (S.pos _).ne'
  rw [e, arc, point_fraction] at h
  exact h

theorem line_cell (x : Subshift S.σ) (u : ℝ) (n : ℤ) (h : (x, u) ∈ cell S n) :
    line S x u = Quot.mk (Seam (symbolic S.σ).shift S.physicalRoof) (stripAt S x u n h) := by
  rw [← line_strip]
  change line S x u = line S (translate x n) (u - cut S x n)
  rw [← line_cut_add, add_sub_cancel]

end LiuLiuMath.CRC.RealSubstitution.VFlow
