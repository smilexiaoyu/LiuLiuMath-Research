import LiuLiuMath.CRC.VFlowLine

/-!
# The variable-height suspension flow

The cells form a locally finite closed cover in base and time together.
On each cell the line is a continuous map into the strip followed by the
quotient projection. Physical translation descends through the seam, and
the change of base formula gives the real action law.
-/

noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.RealSubstitution
open Suspension Set Topology

variable {A : Type} [TopologicalSpace A] [DiscreteTopology A]

namespace VFlow

theorem isClosed_cell (S : RealSubstitution A) (n : ℤ) : IsClosed (cell S n) :=
  (isClosed_le ((continuous_cut S n).comp continuous_fst) continuous_snd).inter
    (isClosed_le continuous_snd ((continuous_cut S (n + 1)).comp continuous_fst))

variable [Finite A] (S : RealSubstitution A)

/-- A point in the half-open cell `n` has a neighborhood meeting only the
closed cells `n - 1` and `n`. Both endpoints vary continuously with the base. -/
theorem locallyFinite_cell : LocallyFinite (cell S) := by
  intro p
  obtain ⟨n, hl, hr⟩ := exists_cell S p.1 p.2
  let D : Set (Subshift S.σ × ℝ) :=
    {q | cut S q.1 (n - 1) < q.2} ∩ {q | q.2 < cut S q.1 (n + 1)}
  have hd : IsOpen D :=
    (isOpen_lt ((continuous_cut S (n - 1)).comp continuous_fst) continuous_snd).inter
      (isOpen_lt continuous_snd ((continuous_cut S (n + 1)).comp continuous_fst))
  have hp : p ∈ D :=
    ⟨((cut_strictMono S p.1) (show n - 1 < n by omega)).trans_le hl, hr⟩
  refine ⟨D, hd.mem_nhds hp, (finite_Icc (n - 1) n).subset ?_⟩
  rintro i ⟨q, hq, hD⟩
  have hi : n - 1 < i + 1 := (cut_strictMono S q.1).lt_iff_lt.mp (hD.1.trans_le hq.2)
  have hj : i < n + 1 := (cut_strictMono S q.1).lt_iff_lt.mp (hq.1.trans_lt hD.2)
  exact ⟨by omega, by omega⟩

theorem continuous_line : Continuous (fun p : Subshift S.σ × ℝ => line S p.1 p.2) := by
  refine (locallyFinite_cell S).continuous ?_ (isClosed_cell S) ?_
  · apply eq_univ_of_forall
    intro p
    obtain ⟨n, hl, hr⟩ := exists_cell S p.1 p.2
    exact mem_iUnion.mpr ⟨n, hl, hr.le⟩
  · intro n
    rw [continuousOn_iff_continuous_domRestrict]
    let f : cell S n → Strip S.physicalRoof :=
      fun q => stripAt S q.val.1 q.val.2 n q.property
    have hf : Continuous f := by
      have hx : Continuous (fun q : cell S n => q.val.1) :=
        continuous_fst.comp continuous_subtype_val
      have hu : Continuous (fun q : cell S n => q.val.2) :=
        continuous_snd.comp continuous_subtype_val
      exact (((continuous_translate n).comp hx).prodMk
        (hu.sub ((continuous_cut S n).comp hx))).subtype_mk _
    exact (continuous_quot_mk.comp hf).congr fun q =>
      (line_cell S q.val.1 q.val.2 n q.property).symm

/-- Add time to the actual height on the strip, then project the extended line. -/
def move (t : ℝ) : S.hull → S.hull :=
  Quot.lift (fun p : Strip S.physicalRoof => line S p.val.1 (p.val.2 + t)) (by
    rintro _ _ ⟨x⟩
    change line S x (1 * S.ℓ (x.val 0) + t) =
      line S ((symbolic S.σ).shift x) (0 * S.ℓ (((symbolic S.σ).shift x).val 0) + t)
    rw [one_mul, zero_mul, zero_add, line_shift])

theorem move_line (t : ℝ) (x : Subshift S.σ) (u : ℝ) :
    move S t (line S x u) = line S x (u + t) := by
  obtain ⟨n, hl, hr⟩ := exists_cell S x u
  change line S (locate S x u).val.1 ((locate S x u).val.2 + t) = _
  rw [locate_val S x u n hl hr]
  change line S (translate x n) (u - cut S x n + t) = _
  rw [← line_cut_add, ← add_assoc, add_sub_cancel]

theorem move_zero (p : S.hull) : move S 0 p = p := by
  induction p using Quot.inductionOn with
  | _ q =>
    change line S q.val.1 (q.val.2 + 0) = _
    rw [add_zero, line_strip]

theorem move_add (a b : ℝ) (p : S.hull) :
    move S (a + b) p = move S a (move S b p) := by
  induction p using Quot.inductionOn with
  | _ q =>
    change line S q.val.1 (q.val.2 + (a + b)) = move S a (line S q.val.1 (q.val.2 + b))
    rw [move_line, add_assoc, add_comm b a]

theorem continuous_move : Continuous (fun p : ℝ × S.hull => move S p.1 p.2) := by
  have hq := isQuotientMap_quot_mk (r := Seam (symbolic S.σ).shift S.physicalRoof)
  refine hq.continuous_lift_prod_right (g := fun p : ℝ × S.hull => move S p.1 p.2) ?_
  have hc : Continuous (fun p : ℝ × Strip S.physicalRoof => (p.2.val.1, p.2.val.2 + p.1)) := by
    fun_prop
  exact (continuous_line S).comp hc

/-- The real flow for the original lengths of the alphabet. -/
def flow : Flow ℝ S.hull where
  toFun := move S
  cont' := continuous_move S
  map_add' := move_add S
  map_zero' := move_zero S

theorem physical_flow : S.Physical (flow S) := by
  intro x t
  change line S x (0 * S.ℓ (x.val 0) + t.val * S.ℓ (x.val 0)) = _
  rw [zero_mul, zero_add, line_arc]

end VFlow

variable [Finite A]

/-- Positive lengths on a finite alphabet give a continuous physical flow. -/
theorem physical_exists (S : RealSubstitution A) : ∃ v : Flow ℝ S.hull, S.Physical v :=
  ⟨VFlow.flow S, VFlow.physical_flow S⟩

end LiuLiuMath.CRC.RealSubstitution
