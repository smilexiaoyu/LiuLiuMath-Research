import RauzyN4.BingOriginalDenseMarks
import RauzyN4.BingActualPairedStage
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic

noncomputable section

open Set Metric Topology

namespace RauzyN4.BingWeightedBoundaryEnergy

open BingOriginalSphereRetraction BingOriginalDenseMarks

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

/-- One fixed positive summable weight for each of the original dense marks. -/
def weight (i : ℕ) : ℝ := ((1 : ℝ) / 2) ^ (i + 1)

theorem weight_pos (i : ℕ) : 0 < weight i := by
  exact pow_pos (by norm_num : (0 : ℝ) < 1 / 2) _

theorem hasSum_weight : HasSum weight 1 := by
  change HasSum (fun i : ℕ => ((1 : ℝ) / 2) ^ (i + 1)) (1 : ℝ)
  have h := hasSum_geometric_two.mul_right ((1 : ℝ) / 2)
  have heq :
      (fun i : ℕ => ((1 : ℝ) / 2) ^ (i + 1)) =
        (fun i : ℕ => ((1 : ℝ) / 2) ^ i * ((1 : ℝ) / 2)) := by
    funext i
    exact pow_succ _ _
  rw [heq]
  convert h using 1 <;> norm_num
  rfl

theorem summable_weight : Summable weight := hasSum_weight.summable

theorem tsum_weight : (∑' i, weight i) = 1 := hasSum_weight.tsum_eq

/-- The loss is measured at the same fixed source parameters at every stage. -/
def energy (G : E ≃ₜ E) : ℝ :=
  ∑' i, weight i *
    dist (G (sphereParameter i).val) (e (sphereParameter i))

/-- Compactness of the parameter sphere provides the bound internally.
No bound on the incoming chart is an external hypothesis. -/
theorem summable_energy (G : E ≃ₜ E) :
    Summable (fun i => weight i *
      dist (G (sphereParameter i).val) (e (sphereParameter i))) := by
  have hc : Continuous (fun p : S2 => dist (G p.val) (e p)) :=
    (G.continuous.comp continuous_subtype_val).dist e.continuous
  obtain ⟨M, hM⟩ := (isCompact_range hc).isBounded.exists_norm_le
  have hb (i : ℕ) :
      dist (G (sphereParameter i).val) (e (sphereParameter i)) ≤ M := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg dist_nonneg] using
      hM _ (mem_range_self (sphereParameter i))
  exact Summable.of_nonneg_of_le
    (fun i => mul_nonneg (weight_pos i).le dist_nonneg)
    (fun i => mul_le_mul_of_nonneg_left (hb i) (weight_pos i).le)
    (summable_weight.mul_right M)

theorem energy_nonneg (G : E ≃ₜ E) : 0 ≤ energy G :=
  tsum_nonneg (fun i => mul_nonneg (weight_pos i).le dist_nonneg)

/-- Nonincrease at every parameter, together with a specified gain at one
fixed dense mark, pays a definite amount of weighted energy. -/
theorem energy_gain_of_mark (G F : E ≃ₜ E) (i : ℕ) (b : ℝ)
    (hall : ∀ p : S2, dist (F p.val) (e p) ≤ dist (G p.val) (e p))
    (hi : dist (F (sphereParameter i).val) (e (sphereParameter i)) + b ≤
      dist (G (sphereParameter i).val) (e (sphereParameter i))) :
    energy F + weight i * b ≤ energy G := by
  let a (n : ℕ) :=
    weight n * dist (G (sphereParameter n).val) (e (sphereParameter n)) -
      weight n * dist (F (sphereParameter n).val) (e (sphereParameter n))
  have ha : Summable a := (summable_energy G).sub (summable_energy F)
  have hnon (n : ℕ) : 0 ≤ a n :=
    sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hall (sphereParameter n)) (weight_pos n).le)
  have hmark : weight i * b ≤ a i := by
    have h := mul_le_mul_of_nonneg_left hi (weight_pos i).le
    dsimp [a]
    nlinarith
  have hsingle : a i ≤ ∑' n, a n := ha.le_tsum i (fun n _ => hnon n)
  have hsum : (∑' n, a n) = energy G - energy F :=
    (summable_energy G).tsum_sub (summable_energy F)
  have hpaid := hmark.trans hsingle
  rw [hsum] at hpaid
  linarith

/-- A strictly better fixed mark gives a strict total energy decrease. -/
theorem energy_lt_of_mark (G F : E ≃ₜ E) (i : ℕ)
    (hall : ∀ p : S2, dist (F p.val) (e p) ≤ dist (G p.val) (e p))
    (hi : dist (F (sphereParameter i).val) (e (sphereParameter i)) <
      dist (G (sphereParameter i).val) (e (sphereParameter i))) :
    energy F < energy G := by
  let b := dist (G (sphereParameter i).val) (e (sphereParameter i)) -
    dist (F (sphereParameter i).val) (e (sphereParameter i))
  have hb : 0 < b := sub_pos.mpr hi
  have hp := energy_gain_of_mark G F i b hall (by dsimp [b]; linarith)
  have hd := mul_pos (weight_pos i) hb
  linarith

end RauzyN4.BingWeightedBoundaryEnergy
