import RauzyN4.BingSmallSphereHomotopy
import RauzyN4.BingSphereSidePush
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
Independent B15 research candidate. Outside the current B14 57-module scope.
Not native validated.

An actual continuous single-side collar of the entire original embedded sphere
is constructed from the original embedding and original small-circle filling
condition. Every time below one is in the actual complementary component;
at time one the entire original sphere is fixed with its original parameters.

The finite-stage and complete-continuous-map telescope proofs are transported
from the author's loop telescope, with the same generic compact source. Here
all stage maps and all small sphere homotopies are supplied by actual geometric
producers. No collar, homotopy sequence, or three-ball filling certificate is
an input to the public theorem. This constructs continuous maps and does not
assert that any level or the whole collar is embedded or PL.
-/

noncomputable section
open Set Topology Metric Classical Filter
open DifferentialGeometry.Topology
open scoped ContinuousMap

namespace RauzyN4.BingSphereSideCollar

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 10000000

private def cutTime (n : ℕ) : unitInterval :=
  ⟨1 - (1 / 2 : ℝ) ^ n, by
    have h0 : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
    have h1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    constructor <;> linarith⟩

private theorem cutTime_zero : cutTime 0 = 0 := by
  apply Subtype.ext
  norm_num [cutTime]

private theorem cutTime_strictMono : StrictMono cutTime := by
  apply strictMono_nat_of_lt_succ
  intro n
  change 1 - (1 / 2 : ℝ) ^ n < 1 - (1 / 2 : ℝ) ^ (n + 1)
  rw [pow_succ]
  have hp : 0 < (1 / 2 : ℝ) ^ n := by positivity
  nlinarith

private theorem cutTime_eventually_above (t : unitInterval) (ht : t < 1) :
    ∃ n, t ≤ cutTime n := by
  have ht' : 0 < 1 - (t : ℝ) := sub_pos.mpr ht
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one ht' (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨n, ?_⟩
  change (t : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ n
  linarith

private def clipParameter (a b t : unitInterval) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (((t : ℝ) - a) / ((b : ℝ) - a))

private theorem continuous_clipParameter (a b : unitInterval) :
    Continuous (clipParameter a b) :=
  continuous_projIcc.comp
    ((continuous_subtype_val.sub continuous_const).div_const _)

private theorem clipParameter_left (a b : unitInterval) : clipParameter a b a = 0 := by
  apply Subtype.ext
  simp [clipParameter]

private theorem clipParameter_of_right_le {a b t : unitInterval}
    (hab : a < b) (hbt : b ≤ t) : clipParameter a b t = 1 := by
  have hden : 0 < (b : ℝ) - a := sub_pos.mpr hab
  have hratio : (1 : ℝ) ≤ ((t : ℝ) - a) / ((b : ℝ) - a) := by
    apply (le_div_iff₀ hden).mpr
    have hbtR : (b : ℝ) ≤ (t : ℝ) := hbt
    simpa only [one_mul] using sub_le_sub_right hbtR (a : ℝ)
  exact Set.projIcc_of_right_le zero_le_one hratio

section FiniteStage

variable {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]

private def appendStage (a b : unitInterval)
    {gamma0 gamma1 : C(Z, Y)} (F : C(unitInterval × Z, Y))
    (H : gamma0.Homotopy gamma1)
    (htail : ∀ z : unitInterval × Z, a ≤ z.1 → F z = gamma0 z.2) :
    C(unitInterval × Z, Y) :=
  ⟨fun z => if z.1 ≤ a then F z else H (clipParameter a b z.1, z.2), by
    apply F.continuous.if_le
      (H.continuous.comp (((continuous_clipParameter a b).comp continuous_fst).prodMk
        continuous_snd)) continuous_fst continuous_const
    intro z hz
    change F z = H (clipParameter a b z.1, z.2)
    rw [htail z hz.ge, hz, clipParameter_left]
    exact (H.apply_zero z.2).symm⟩

private theorem appendStage_keep (a b : unitInterval)
    {gamma0 gamma1 : C(Z, Y)} (F : C(unitInterval × Z, Y))
    (H : gamma0.Homotopy gamma1)
    (htail : ∀ z : unitInterval × Z, a ≤ z.1 → F z = gamma0 z.2)
    (z : unitInterval × Z) (hz : z.1 ≤ a) :
    appendStage a b F H htail z = F z := by
  simp only [appendStage, ContinuousMap.coe_mk, if_pos hz]

private theorem appendStage_tail {a b : unitInterval} (hab : a < b)
    {gamma0 gamma1 : C(Z, Y)} (F : C(unitInterval × Z, Y))
    (H : gamma0.Homotopy gamma1)
    (htail : ∀ z : unitInterval × Z, a ≤ z.1 → F z = gamma0 z.2)
    (z : unitInterval × Z) (hz : b ≤ z.1) :
    appendStage a b F H htail z = gamma1 z.2 := by
  have hza : ¬z.1 ≤ a := not_le.mpr (hab.trans_le hz)
  simp only [appendStage, ContinuousMap.coe_mk, if_neg hza,
    clipParameter_of_right_le hab hz, H.apply_one]

private theorem appendStage_mem {U : Set Y} (a b : unitInterval)
    {gamma0 gamma1 : C(Z, Y)} (F : C(unitInterval × Z, Y))
    (H : gamma0.Homotopy gamma1)
    (htail : ∀ z : unitInterval × Z, a ≤ z.1 → F z = gamma0 z.2)
    (hF : range F ⊆ U) (hH : ∀ z, H z ∈ U) :
    range (appendStage a b F H htail) ⊆ U := by
  rintro y ⟨z, rfl⟩
  change (if z.1 ≤ a then F z else H (clipParameter a b z.1, z.2)) ∈ U
  split_ifs
  · exact hF ⟨z, rfl⟩
  · exact hH _

end FiniteStage

section MetricStage

variable {Z Y : Type*} [TopologicalSpace Z] [CompactSpace Z]
  [MetricSpace Y] [CompleteSpace Y]

private theorem appendStage_dist_le (a b : unitInterval)
    {gamma0 gamma1 : C(Z, Y)} (F : C(unitInterval × Z, Y))
    (H : gamma0.Homotopy gamma1)
    (htail : ∀ z : unitInterval × Z, a ≤ z.1 → F z = gamma0 z.2)
    {w : ℝ} (hw : 0 ≤ w) (hH : ∀ z, dist (H z) (gamma0 z.2) ≤ w) :
    dist F (appendStage a b F H htail) ≤ w := by
  apply (ContinuousMap.dist_le hw).mpr
  intro z
  by_cases hz : z.1 ≤ a
  · rw [appendStage_keep a b F H htail z hz, dist_self]
    exact hw
  · have hza : a ≤ z.1 := (lt_of_not_ge hz).le
    change dist (F z) (if z.1 ≤ a then F z else H (clipParameter a b z.1, z.2)) ≤ w
    rw [if_neg hz, htail z hza, dist_comm]
    exact hH _

/-- An internal construction lemma.  All limiting maps and all finite
stages are constructed here, rather than supplied as certificates. -/
private theorem exists_telescope
    {U : Set Y} (gamma : ℕ → C(Z, Y)) (gammaLimit : C(Z, Y))
    (hgamma : ∀ n, range (gamma n) ⊆ U)
    (hgammaLimit : ∀ z, Tendsto (fun n => gamma n z) atTop (𝓝 (gammaLimit z)))
    (H : ∀ n, (gamma n).Homotopy (gamma (n + 1)))
    (hHU : ∀ n z, H n z ∈ U)
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (hsum : Summable w)
    (hHnear : ∀ n z, dist (H n z) (gamma n z.2) ≤ w n) :
    ∃ F : C(unitInterval × Z, Y),
      (∀ z, F (0, z) = gamma 0 z) ∧
      (∀ z, F (1, z) = gammaLimit z) ∧
      (∀ t z, t < 1 → F (t, z) ∈ U) ∧
      ∀ z : unitInterval × Z, dist (F z) (gamma 0 z.2) ≤ ∑' n, w n := by
  let Stage (n : ℕ) :=
    {F : C(unitInterval × Z, Y) // range F ⊆ U ∧
      ∀ z : unitInterval × Z, cutTime n ≤ z.1 → F z = gamma n z.2}
  let initial : Stage 0 :=
    ⟨⟨fun z => gamma 0 z.2, (gamma 0).continuous.comp continuous_snd⟩,
      (by rintro y ⟨z, rfl⟩; exact hgamma 0 ⟨z.2, rfl⟩), fun _ _ => rfl⟩
  let step (n : ℕ) (F : Stage n) : Stage (n + 1) :=
    ⟨appendStage (cutTime n) (cutTime (n + 1)) F.val (H n) F.property.2,
      appendStage_mem _ _ _ _ F.property.2 F.property.1 (hHU n),
      fun z hz => appendStage_tail (cutTime_strictMono (Nat.lt_succ_self n))
        F.val (H n) F.property.2 z hz⟩
  let stage : (n : ℕ) → Stage n := fun n => Nat.rec initial step n
  let F (n : ℕ) : C(unitInterval × Z, Y) := (stage n).val
  have hFtail (n : ℕ) (z : unitInterval × Z) (hz : cutTime n ≤ z.1) :
      F n z = gamma n z.2 := (stage n).property.2 z hz
  have hFkeep (n : ℕ) (z : unitInterval × Z) (hz : z.1 ≤ cutTime n) :
      F (n + 1) z = F n z :=
    appendStage_keep _ _ (F n) (H n) (stage n).property.2 z hz
  have hFdist (n : ℕ) : dist (F n) (F (n + 1)) ≤ w n :=
    appendStage_dist_le _ _ (F n) (H n) (stage n).property.2 (hw n) (hHnear n)
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_dist_le_of_summable w hFdist hsum)
  have hGeval (z : unitInterval × Z) :
      Tendsto (fun n => F n z) atTop (𝓝 (G z)) :=
    (ContinuousMap.tendsto_iff_tendstoUniformly.mp hG).tendsto_at z
  have hzero (n : ℕ) (z : Z) : F n (0, z) = gamma 0 z := by
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [hFkeep n (0, z) (cutTime n).property.1]
        exact ih
  have hstationary (n m : ℕ) (hnm : n ≤ m)
      (z : unitInterval × Z) (hz : z.1 ≤ cutTime n) : F m z = F n z := by
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hnm ih =>
        rw [hFkeep m z (hz.trans (cutTime_strictMono.monotone hnm))]
        exact ih
  have hGstationary (n : ℕ) (z : unitInterval × Z) (hz : z.1 ≤ cutTime n) :
      G z = F n z := by
    have hevent : (fun m => F m z) =ᶠ[atTop] fun _ => F n z :=
      eventually_atTop.mpr ⟨n, fun m hnm => hstationary n m hnm z hz⟩
    exact tendsto_nhds_unique (hGeval z) (tendsto_const_nhds.congr' hevent.symm)
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · intro z
    have hconstant : Tendsto (fun n => F n (0, z)) atTop (𝓝 (gamma 0 z)) := by
      simpa only [hzero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => gamma 0 z) atTop (𝓝 (gamma 0 z)))
    exact tendsto_nhds_unique (hGeval (0, z)) hconstant
  · intro z
    have hconstant : ∀ n, F n (1, z) = gamma n z :=
      fun n => hFtail n (1, z) (cutTime n).property.2
    have hlimit : Tendsto (fun n => F n (1, z)) atTop (𝓝 (gammaLimit z)) := by
      simpa only [hconstant] using hgammaLimit z
    exact tendsto_nhds_unique (hGeval (1, z)) hlimit
  · intro t z ht
    obtain ⟨n, hn⟩ := cutTime_eventually_above t ht
    rw [hGstationary n (t, z) hn]
    exact (stage n).property.1 ⟨(t, z), rfl⟩
  · intro z
    have hm := dist_le_tsum_of_dist_le_of_tendsto₀ w hFdist hsum hG
    have hp := (ContinuousMap.dist_apply_le_dist z (f := F 0) (g := G)).trans hm
    have hp' : dist (gamma 0 z.2) (G z) ≤ ∑' n, w n := hp
    rw [dist_comm]
    exact hp'

end MetricStage

/-- The entire original sphere is the exact final boundary of an actual
continuous cylinder, whose earlier levels are wholly inside the chosen side.
The whole cylinder is close to the same original sphere parameter. -/
theorem exists_original_sphere_side_collar
    (e : C(↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      EuclideanSpace ℝ (Fin 3))) (he : IsEmbedding e)
    (a : EuclideanSpace ℝ (Fin 3)) (ha : a ∈ (range e)ᶜ)
    (hfill : BingCircleControl.SmallCircleFilling (range e)ᶜ)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ (F0 : C(↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        EuclideanSpace ℝ (Fin 3)))
      (H : C(unitInterval × ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        EuclideanSpace ℝ (Fin 3))),
      range F0 ⊆ connectedComponentIn (range e)ᶜ a ∧
      (∀ q, dist (F0 q) (e q) < epsilon) ∧
      (∀ z, H (0, z) = F0 z) ∧
      (∀ z, H (1, z) = e z) ∧
      (∀ t z, t < 1 → H (t, z) ∈ connectedComponentIn (range e)ᶜ a) ∧
      ∀ z : unitInterval × ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        dist (H z) (e z.2) < epsilon := by
  let U := connectedComponentIn (range e)ᶜ a
  let B : ℝ := epsilon / 4
  have hB : 0 < B := by dsimp [B]; positivity
  let w : ℕ → ℝ := fun n => B / 2 / 2 ^ n
  have hw (n : ℕ) : 0 < w n := by dsimp [w]; positivity
  have hwB (n : ℕ) : w n ≤ B / 2 := by
    dsimp only [w]
    exact div_le_self (half_pos hB).le (one_le_pow₀ (by norm_num))
  have hwsum : Summable w := summable_geometric_two' B
  have hwtsum : ∑' n, w n = B := tsum_geometric_two' B
  have hwzero : Tendsto w atTop (𝓝 0) := hwsum.tendsto_atTop_zero
  choose delta hdelta hdeltaW hhomotopy using fun n =>
    BingSmallSphereHomotopy.exists_uniform_small_homotopy_near_original_sphere
      e he a ha hfill (half_pos (hw n))
  let alpha : ℕ → ℝ := fun n => min (delta n) (delta (n - 1)) / 4
  have halpha (n : ℕ) : 0 < alpha n := by
    dsimp only [alpha]
    exact div_pos (lt_min (hdelta n) (hdelta (n - 1))) (by norm_num)
  have halphaD (n : ℕ) : alpha n ≤ delta n / 4 :=
    div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have halphaPrev (n : ℕ) : alpha (n + 1) ≤ delta n / 4 := by
    simpa only [alpha, Nat.add_sub_cancel] using
      (div_le_div_of_nonneg_right (min_le_right (delta (n + 1)) (delta n))
        (by norm_num : (0 : ℝ) ≤ 4))
  have halphaW (n : ℕ) : alpha n ≤ w n / 8 := by
    have h := halphaD n
    have hd := hdeltaW n
    linarith
  choose maps hmapsU hmapsNear using fun n =>
    BingSphereSidePush.exists_sphere_map_into_component e he a ha hfill (halpha n)
  have hnearCurrent (n : ℕ) (z : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
      dist (maps n z) (e z) < delta n := by
    have hn := hmapsNear n z
    have haD := halphaD n
    have hd := hdelta n
    linarith
  have hnearNext (n : ℕ) (z : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
      dist (maps (n + 1) z) (e z) < delta n := by
    have hn := hmapsNear (n + 1) z
    have haD := halphaPrev n
    have hd := hdelta n
    linarith
  choose H hH using fun n =>
    hhomotopy n (maps n) (maps (n + 1)) (hmapsU n) (hmapsU (n + 1))
      (hnearCurrent n) (hnearNext n)
  have hHnear (n : ℕ)
      (z : unitInterval × ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
      dist (H n z) (maps n z.2) ≤ w n := by
    have hh := (hH n z).2
    have hm := hmapsNear n z.2
    have haW := halphaW n
    have hp := hw n
    have ht := dist_triangle (H n z) (e z.2) (maps n z.2)
    rw [dist_comm (e z.2) (maps n z.2)] at ht
    linarith
  have hmapsLimit (z : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
      Tendsto (fun n => maps n z) atTop (𝓝 (e z)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hwzero
    have h := (hmapsNear n z).trans_le (halphaW n)
    have hp := hw n
    linarith
  obtain ⟨G, hG0, hG1, hGU, hGnear⟩ :=
    exists_telescope maps e hmapsU hmapsLimit H
      (fun n z => (hH n z).1) w (fun n => (hw n).le) hwsum hHnear
  refine ⟨maps 0, G, hmapsU 0, ?_, hG0, hG1, hGU, ?_⟩
  · intro q
    have hnear := (hmapsNear 0 q).trans_le (halphaW 0)
    have hb := hwB 0
    dsimp only [B] at hb
    linarith
  · intro z
    have hnear := hGnear z
    rw [hwtsum] at hnear
    have h0 := (hmapsNear 0 z.2).trans_le (halphaW 0)
    have hb := hwB 0
    have ht := dist_triangle (G z) (maps 0 z.2) (e z.2)
    dsimp only [B] at hnear hb
    linarith

end RauzyN4.BingSphereSideCollar
