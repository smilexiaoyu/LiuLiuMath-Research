import RauzyN4.R148ActualExcursionIntervals
import RauzyN4.R148ActualSecondAttachmentSmallPaths
import RauzyN4.R148ActualStoppingCellSmallPathHomotopy
import RauzyN4.R148SmallExcursionHomotopyPasting
import RauzyN4.UniformRootPaths
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Subpath

/-!
Arbitrary-endpoint E1 for a literal finite union of complete stopping cells
and one additional complete cell. Compactness and closedness are derived
from the actual cells; local path connectedness of their whole attachment
is the natural geometric input of this generic theorem.

Every off-old parameter component is obtained from the continuous path.
The at most two terminal components are retained identically. A single
graded family replaces the remaining short excursions, and FA proves its
global continuity. A finite endpoint partition controls every whole subpath.
No component, strip family, final homotopy, or finite partition is supplied.

The final instance uses FD for the complete fixed second predecessor domain.
No all-layer attachment classifier, individual-old-cell subdivision, or
uniform local loop nullhomotopy is established here.
Uncompiled staging candidate; root exclusively owns native verification.
-/

noncomputable section
open Set Filter Topology
open scoped Classical unitInterval

namespace RauzyN4.R148ArbitraryEndpointClosedSegmentation
open OriginalStopping
open R148ActualCofinalStoppingCores

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private def oldUnion (old : Finset Blocks) : Set stablePlane :=
  ⋃ b ∈ old, planeCell b

private theorem oldUnion_compact (old : Finset Blocks) : IsCompact (oldUnion old) :=
  old.isCompact_biUnion (fun b _ => whole_planeCell_isCompact b)

private theorem oldUnion_closed (old : Finset Blocks) : IsClosed (oldUnion old) :=
  (oldUnion_compact old).isClosed

private theorem attachment_uniform_paths (old : Finset Blocks) (blocks : Blocks)
    (hl : LocallyPathConnectedSpace ↥(oldUnion old ∩ planeCell blocks)) :
    ∀ ε > 0, ∃ δ > 0,
      ∀ x ∈ oldUnion old ∩ planeCell blocks,
      ∀ y ∈ oldUnion old ∩ planeCell blocks, dist x y < δ →
        ∃ q : Path x y, ∀ t,
          q t ∈ oldUnion old ∩ planeCell blocks ∧ dist (q t) x < ε := by
  let S : Set stablePlane := oldUnion old ∩ planeCell blocks
  letI : CompactSpace ↥S := isCompact_iff_compactSpace.mp
    ((oldUnion_compact old).inter_right (planeCell_isClosed blocks))
  letI : LocallyPathConnectedSpace ↥S := hl
  intro ε hε
  obtain ⟨δ, hδ, hpath⟩ := compact_locallyPathConnected_uniform_paths (X := ↥S) ε hε
  refine ⟨δ, hδ, ?_⟩
  intro x hx y hy hxy
  let a : ↥S := ⟨x, hx⟩
  let b : ↥S := ⟨y, hy⟩
  obtain ⟨q, hq⟩ := hpath a b hxy
  refine ⟨q.map continuous_subtype_val, ?_⟩
  intro t
  exact ⟨(q t).property, hq t⟩

/- Distinct actual component SETS are the indices. The open Ioo associated
with a terminal leaves only its original endpoint out, which is fixed. -/
private theorem arbitrary_component_family
    {x y : stablePlane} (old : Finset Blocks) (blocks : Blocks)
    (p : Path x y) (hcover : ∀ t : I, p t ∈ oldUnion old ∪ planeCell blocks) :
    ∃ (J : Type) (l r : J → I) (T : Set J),
      (∀ j, l j < r j) ∧
      Pairwise (fun j k => Disjoint (Ioo (l j) (r j)) (Ioo (l k) (r k))) ∧
      (∀ j, ∀ t ∈ Ioo (l j) (r j), p t ∉ oldUnion old) ∧
      (∀ t ∈ Ioo (0 : I) 1, p t ∉ oldUnion old →
        ∃ j, t ∈ Ioo (l j) (r j)) ∧
      (∀ j, ∀ t ∈ Icc (l j) (r j), p t ∈ planeCell blocks) ∧
      (∀ j, j ∉ T → p (l j) ∈ oldUnion old ∩ planeCell blocks ∧
        p (r j) ∈ oldUnion old ∩ planeCell blocks) ∧ T.Finite := by
  classical
  let O : Set I := (p ⁻¹' oldUnion old)ᶜ
  let J : Type := {S : Set I // ∃ z ∈ O, S = connectedComponentIn O z}
  have hrepresentative (j : J) : ∃ z ∈ O, j.val = connectedComponentIn O z :=
    j.property
  choose z hz hset using hrepresentative
  have hextract (j : J) : ∃ a b : I, a < b ∧
      Ioo a b ⊆ j.val ∧
      (∀ t ∈ j.val, t ∈ Ioo (0 : I) 1 → t ∈ Ioo a b) ∧
      (∀ t ∈ Icc a b, p t ∈ planeCell blocks) ∧
      ((p a ∈ oldUnion old ∧ p b ∈ oldUnion old) ∨
        (0 : I) ∈ j.val ∨ (1 : I) ∈ j.val) := by
    obtain ⟨a, b, hab, hc⟩ :=
      RauzyN4.R148ActualExcursionIntervals.closed_cover_excursion_interval_classification
        p (oldUnion old) (planeCell blocks) (oldUnion_closed old)
        (planeCell_isClosed blocks) hcover (z j) (hz j)
    rcases hc with ⟨hc, ha, hb, hw⟩ | ⟨hc, hb, hw⟩ | ⟨hc, ha, hw⟩ | ⟨hc, hw⟩
    · refine ⟨a, b, hab, ?_, ?_, hw, Or.inl ⟨ha.1, hb.1⟩⟩
      · intro t ht
        rw [hset j, hc]
        exact ht
      · intro t ht _
        rw [hset j, hc] at ht
        exact ht
    · have h0b : (0 : I) < b := lt_of_le_of_lt unitInterval.nonneg' hab
      refine ⟨0, b, h0b, ?_, ?_, hw, Or.inr (Or.inl ?_)⟩
      · intro t ht
        rw [hset j, hc]
        exact ⟨ht.1.le, ht.2⟩
      · intro t ht hi
        rw [hset j, hc] at ht
        exact ⟨hi.1, ht.2⟩
      · rw [hset j, hc]
        exact ⟨le_rfl, h0b⟩
    · have ha1 : a < (1 : I) := lt_of_lt_of_le hab unitInterval.le_one'
      refine ⟨a, 1, ha1, ?_, ?_, hw, Or.inr (Or.inr ?_)⟩
      · intro t ht
        rw [hset j, hc]
        exact ⟨ht.1, ht.2.le⟩
      · intro t ht hi
        rw [hset j, hc] at ht
        exact ⟨ht.1, hi.2⟩
      · rw [hset j, hc]
        exact ⟨ha1, le_rfl⟩
    · have h01 : (0 : I) < 1 := by change (0 : ℝ) < 1; norm_num
      refine ⟨0, 1, h01, ?_, (fun _ _ hi => hi),
        (fun t _ => hw t), Or.inr (Or.inl ?_)⟩
      · intro t _
        rw [hset j, hc]
        exact mem_univ _
      · rw [hset j, hc]
        exact mem_univ _
  choose l r hlt hsub hinterior hwhole hterminal using hextract
  have component_eq (j k : J) (t : I) (hj : t ∈ j.val) (hk : t ∈ k.val) : j = k := by
    have hj' : t ∈ connectedComponentIn O (z j) := (hset j) ▸ hj
    have hk' : t ∈ connectedComponentIn O (z k) := (hset k) ▸ hk
    apply Subtype.ext
    exact (hset j).trans (((connectedComponentIn_eq hj').trans
      (connectedComponentIn_eq hk').symm).trans (hset k).symm)
  have hdisj : Pairwise
      (fun j k : J => Disjoint (Ioo (l j) (r j)) (Ioo (l k) (r k))) := by
    intro j k hjk
    apply Set.disjoint_left.mpr
    intro t htj htk
    exact hjk (component_eq j k t (hsub j htj) (hsub k htk))
  let T : Set J := {j | ¬(p (l j) ∈ oldUnion old ∧ p (r j) ∈ oldUnion old)}
  have h0finite : ({j : J | (0 : I) ∈ j.val} : Set J).Finite := by
    apply Set.Subsingleton.finite
    intro j hj k hk
    exact component_eq j k 0 hj hk
  have h1finite : ({j : J | (1 : I) ∈ j.val} : Set J).Finite := by
    apply Set.Subsingleton.finite
    intro j hj k hk
    exact component_eq j k 1 hj hk
  have hT : T.Finite := (h0finite.union h1finite).subset (by
    intro j hj
    rcases hterminal j with h | h
    · exact False.elim (hj h)
    · exact h)
  refine ⟨J, l, r, T, hlt, hdisj, ?_, ?_, hwhole, ?_, hT⟩
  · intro j t ht
    exact connectedComponentIn_subset O (z j) ((hset j) ▸ hsub j ht)
  · intro t hi ht
    let j : J := ⟨connectedComponentIn O t, t, ht, rfl⟩
    refine ⟨j, hinterior j t ?_ hi⟩
    exact mem_connectedComponentIn ht
  · intro j hj
    have he : p (l j) ∈ oldUnion old ∧ p (r j) ∈ oldUnion old := not_not.mp hj
    exact ⟨⟨he.1, hwhole j (l j) ⟨le_rfl, (hlt j).le⟩⟩,
      ⟨he.2, hwhole j (r j) ⟨(hlt j).le, le_rfl⟩⟩⟩

private def errorScale (ρ : ℝ) (n : ℕ) : ℝ := (ρ / 3) * (1 / 2 : ℝ) ^ n

private theorem errorScale_pos {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    0 < errorScale ρ n :=
  mul_pos (div_pos hρ (by norm_num)) (pow_pos (by norm_num) n)

private theorem errorScale_antitone {ρ : ℝ} (hρ : 0 < ρ) :
    Antitone (errorScale ρ) := by
  apply antitone_nat_of_succ_le
  intro n
  have hn : 0 < errorScale ρ n := errorScale_pos hρ n
  change (ρ / 3) * (1 / 2 : ℝ) ^ (n + 1) ≤ errorScale ρ n
  rw [pow_succ, ← mul_assoc]
  change errorScale ρ n * (1 / 2 : ℝ) ≤ errorScale ρ n
  linarith

private theorem errorScale_tendsto (ρ : ℝ) :
    Tendsto (errorScale ρ) atTop (𝓝 (0 : ℝ)) := by
  have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) < 1)
  change Tendsto (fun n : ℕ => (ρ / 3) * (1 / 2 : ℝ) ^ n) atTop (𝓝 (0 : ℝ))
  simpa only [mul_zero] using hpow.const_mul (ρ / 3)

private def decreasingThreshold (thresholdBase : ℕ → ℝ) : ℕ → ℝ
  | 0 => thresholdBase 0
  | n + 1 => min (decreasingThreshold thresholdBase n) (thresholdBase (n + 1))

private theorem decreasingThreshold_pos (thresholdBase : ℕ → ℝ) (hthresholdBase : ∀ n, 0 < thresholdBase n) :
    ∀ n, 0 < decreasingThreshold thresholdBase n := by
  intro n
  induction n with
  | zero => exact hthresholdBase 0
  | succ n ih => exact lt_min ih (hthresholdBase (n + 1))

private theorem decreasingThreshold_le (thresholdBase : ℕ → ℝ) (n : ℕ) :
    decreasingThreshold thresholdBase n ≤ thresholdBase n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact min_le_right _ _

private theorem decreasingThreshold_antitone (thresholdBase : ℕ → ℝ) :
    Antitone (decreasingThreshold thresholdBase) :=
  antitone_nat_of_succ_le (fun _ => min_le_left _ _)

private theorem interval_dist_left_le {l r t : I} (ht : t ∈ Icc l r) :
    dist t l ≤ (r : ℝ) - (l : ℝ) := by
  change dist (t : ℝ) (l : ℝ) ≤ (r : ℝ) - (l : ℝ)
  rw [Real.dist_eq, abs_of_nonneg
    (sub_nonneg.mpr (show (l : ℝ) ≤ (t : ℝ) from ht.1))]
  exact sub_le_sub_right (show (t : ℝ) ≤ (r : ℝ) from ht.2) (l : ℝ)

/- The one family is selected before its shrinking-tail modulus.
Terminal components join the finite retained set and carry identity strips. -/
private theorem finite_cell_fixed_shrinking_strips
    {J : Type*} {x y : stablePlane} (old : Finset Blocks) (blocks : Blocks)
    (hcontact : LocallyPathConnectedSpace ↥(oldUnion old ∩ planeCell blocks))
    (ρ : ℝ) (hρ : 0 < ρ) (p : Path x y) (l r : J → I)
    (hlt : ∀ j, l j < r j)
    (hdisj : Pairwise (fun j k => Disjoint (Ioo (l j) (r j)) (Ioo (l k) (r k))))
    (T : Set J) (hT : T.Finite)
    (hend : ∀ j, j ∉ T → p (l j) ∈ oldUnion old ∩ planeCell blocks ∧
      p (r j) ∈ oldUnion old ∩ planeCell blocks)
    (hcell : ∀ j, ∀ t ∈ Icc (l j) (r j), p t ∈ planeCell blocks) :
    ∃ (H : J → C(I × I, stablePlane)) (τ₀ : ℝ) (L : Set J),
      0 < τ₀ ∧ L = {j | τ₀ ≤ (r j : ℝ) - (l j : ℝ)} ∪ T ∧
      (∀ j u, H j (l j, u) = p (l j)) ∧
      (∀ j u, H j (r j, u) = p (r j)) ∧
      (∀ j, ∀ t ∈ Icc (l j) (r j), H j (t, 0) = p t) ∧
      (∀ j, ∀ t ∈ Icc (l j) (r j), ∀ u, H j (t, u) ∈ planeCell blocks) ∧
      (∀ j, ∀ t ∈ Icc (l j) (r j), ∀ u, dist (H j (t, u)) (p t) < ρ) ∧
      (∀ ε > 0, ∃ τ > 0, ∀ j, (r j : ℝ) - (l j : ℝ) < τ →
        ∀ t ∈ Icc (l j) (r j), ∀ u, dist (H j (t, u)) (p t) < ε) ∧
      L.Finite ∧
      (∀ j, j ∉ L → ∀ t ∈ Icc (l j) (r j), H j (t, 1) ∈ oldUnion old) ∧
      ∀ j, j ∈ L → ∀ z : I × I, H j z = p z.1 := by
  classical
  let e : ℕ → ℝ := errorScale ρ
  have hepos (n : ℕ) : 0 < e n := errorScale_pos hρ n
  have heanti : Antitone e := errorScale_antitone hρ
  have hezero : Tendsto e atTop (𝓝 (0 : ℝ)) := errorScale_tendsto ρ
  have hFB (n : ℕ) :=
    RauzyN4.R148ActualStoppingCellSmallPathHomotopy.originalStopping_planeCell_uniform_small_subpath_strip
      blocks (e n) (hepos n)
  choose dB hdB hdBe hfill using hFB
  have hFD (n : ℕ) := attachment_uniform_paths old blocks hcontact (dB n) (hdB n)
  choose dC hdC hpath using hFD
  let η : ℕ → ℝ := fun n => min (e n) (min (dB n) (dC n))
  have hηpos (n : ℕ) : 0 < η n := lt_min (hepos n) (lt_min (hdB n) (hdC n))
  have hηe (n : ℕ) : η n ≤ e n := min_le_left _ _
  have hηB (n : ℕ) : η n ≤ dB n := (min_le_right _ _).trans (min_le_left _ _)
  have hηC (n : ℕ) : η n ≤ dC n := (min_le_right _ _).trans (min_le_right _ _)
  have huc : UniformContinuous p := uniformContinuousOn_univ.mp
    (isCompact_univ.uniformContinuousOn_of_continuous p.continuous.continuousOn)
  have hmodulus (n : ℕ) : ∃ μ > 0, ∀ s t : I,
      dist s t < μ → dist (p s) (p t) < η n := by
    obtain ⟨μ, hμ, hm⟩ := Metric.uniformContinuous_iff.mp huc (η n) (hηpos n)
    exact ⟨μ, hμ, fun s t h => hm (a := s) (b := t) h⟩
  choose μ hμ hclose using hmodulus
  let thresholdBase : ℕ → ℝ := fun n => min (μ n) (e n)
  let τ : ℕ → ℝ := decreasingThreshold thresholdBase
  have hτpos (n : ℕ) : 0 < τ n :=
    decreasingThreshold_pos thresholdBase (fun n => lt_min (hμ n) (hepos n)) n
  have hτanti : Antitone τ := decreasingThreshold_antitone thresholdBase
  have hτμ (n : ℕ) : τ n ≤ μ n :=
    (decreasingThreshold_le thresholdBase n).trans (min_le_left _ _)
  have hτe (n : ℕ) : τ n ≤ e n :=
    (decreasingThreshold_le thresholdBase n).trans (min_le_right _ _)
  let d : J → ℝ := fun j => (r j : ℝ) - (l j : ℝ)
  have hdpos (j : J) : 0 < d j := sub_pos.mpr (hlt j)
  have hfailure (j : J) : ∃ n : ℕ, ¬ d j < τ n := by
    obtain ⟨n, hn⟩ := (hezero.eventually (Iio_mem_nhds (hdpos j))).exists
    refine ⟨n, ?_⟩
    exact not_lt_of_ge (le_of_lt (lt_of_le_of_lt (hτe n) hn))
  let m : J → ℕ := fun j => Nat.find (hfailure j)
  let grade : J → ℕ := fun j => m j - 1
  have hmfail (j : J) : ¬ d j < τ (m j) := Nat.find_spec (hfailure j)
  have hgrade (j : J) (h0 : d j < τ 0) :
      d j < τ (grade j) ∧ ∀ n : ℕ, d j < τ n → n ≤ grade j := by
    have hmpos : 0 < m j := by
      by_contra hm
      have hm0 : m j = 0 := by omega
      apply hmfail j
      rw [hm0]
      exact h0
    have hgm : grade j < m j := by dsimp only [grade]; omega
    have hg : d j < τ (grade j) :=
      not_not.mp (Nat.find_min (hfailure j) hgm)
    refine ⟨hg, ?_⟩
    intro n hn
    have hnm : n < m j := by
      by_contra h
      exact hmfail j (lt_of_lt_of_le hn (hτanti (Nat.le_of_not_gt h)))
    dsimp only [grade]
    omega
  have hdata (j : J) : ∃ S : C(I × I, stablePlane),
      (∀ u, S (l j, u) = p (l j)) ∧
      (∀ u, S (r j, u) = p (r j)) ∧
      (∀ t ∈ Icc (l j) (r j), S (t, 0) = p t) ∧
      (∀ t ∈ Icc (l j) (r j), ∀ u, S (t, u) ∈ planeCell blocks) ∧
      (d j < τ 0 ∧ j ∉ T → ∀ t ∈ Icc (l j) (r j), S (t, 1) ∈ oldUnion old) ∧
      (¬(d j < τ 0 ∧ j ∉ T) → ∀ z : I × I, S z = p z.1) ∧
      ∀ t ∈ Icc (l j) (r j), ∀ u,
        dist (S (t, u)) (p t) < 2 * e (grade j) := by
    by_cases hshort : d j < τ 0 ∧ j ∉ T
    · have h0 : d j < τ 0 := hshort.1
      have hjT : j ∉ T := hshort.2
      have hg : d j < τ (grade j) := (hgrade j h0).1
      have hnear (t : I) (ht : t ∈ Icc (l j) (r j)) :
          dist (p t) (p (l j)) < η (grade j) := by
        apply hclose (grade j) t (l j)
        exact lt_of_le_of_lt (interval_dist_left_le ht)
          (lt_of_lt_of_le hg (hτμ (grade j)))
      have hlr : dist (p (l j)) (p (r j)) < dC (grade j) := by
        rw [dist_comm]
        exact lt_of_lt_of_le (hnear (r j) ⟨(hlt j).le, le_rfl⟩) (hηC (grade j))
      obtain ⟨q, hq⟩ := hpath (grade j) (p (l j)) (hend j hjT).1
        (p (r j)) (hend j hjT).2 hlr
      have hpB (t : I) (ht : t ∈ Icc (l j) (r j)) :
          p t ∈ planeCell blocks ∩ Metric.ball (p (l j)) (dB (grade j)) :=
        ⟨hcell j t ht, Metric.mem_ball.mpr
          (lt_of_lt_of_le (hnear t ht) (hηB (grade j)))⟩
      have hqB (v : I) :
          q v ∈ planeCell blocks ∩ Metric.ball (p (l j)) (dB (grade j)) :=
        ⟨(hq v).1.2, Metric.mem_ball.mpr (hq v).2⟩
      obtain ⟨S, hSl, hSr, hSb, hSt, hSc⟩ := hfill (grade j)
        (p (l j)) (hend j hjT).1.2 x y p (l j) (r j) (hlt j) q hpB hqB
      refine ⟨S, hSl, hSr, hSb, ?_, ?_, ?_, ?_⟩
      · intro t ht u
        exact (hSc (t, u)).1
      · intro _ t ht
        have ht' : t ∈ range (Set.Icc.convexComb (l j) (r j)) := by
          rw [Path.range_subpathAux (l j) (r j), Set.uIcc_of_le (hlt j).le]
          exact ht
        obtain ⟨v, hv⟩ := ht'
        rw [← hv, hSt v]
        exact (hq v).1.1
      · intro h
        exact False.elim (h hshort)
      · intro t ht u
        have hH : dist (S (t, u)) (p (l j)) < e (grade j) :=
          Metric.mem_ball.mp (hSc (t, u)).2
        have hp : dist (p (l j)) (p t) < η (grade j) := by
          rw [dist_comm]
          exact hnear t ht
        have hη := hηe (grade j)
        have htri := dist_triangle (S (t, u)) (p (l j)) (p t)
        linarith
    · let S : C(I × I, stablePlane) :=
        ⟨fun z => p z.1, p.continuous.comp continuous_fst⟩
      refine ⟨S, (fun _ => rfl), (fun _ => rfl), (fun _ _ => rfl),
        ?_, ?_, (fun _ _ => rfl), ?_⟩
      · intro t ht u
        exact hcell j t ht
      · intro h
        exact False.elim (hshort h)
      · intro t ht u
        change dist (p t) (p t) < 2 * e (grade j)
        rw [dist_self]
        exact mul_pos (by norm_num) (hepos (grade j))
  choose H hleft hright hbottom hcarrier htop hidentity hbound using hdata
  let L : Set J := {j | τ 0 ≤ d j} ∪ T
  have hL : L.Finite :=
    (RauzyN4.R148SmallExcursionHomotopyPasting.disjoint_intervals_long_finite
      l r hlt hdisj (τ 0) (hτpos 0)).union hT
  have hρbound : ∀ j, ∀ t ∈ Icc (l j) (r j), ∀ u,
      dist (H j (t, u)) (p t) < ρ := by
    intro j t ht u
    have he0 : e (grade j) ≤ e 0 := heanti (Nat.zero_le _)
    have hbase : 2 * e 0 < ρ := by
      change 2 * ((ρ / 3) * (1 / 2 : ℝ) ^ 0) < ρ
      rw [pow_zero, mul_one]
      linarith
    exact lt_of_lt_of_le (hbound j t ht u) (by linarith)
  have hsmall : ∀ ε > 0, ∃ s > 0, ∀ j, d j < s →
      ∀ t ∈ Icc (l j) (r j), ∀ u, dist (H j (t, u)) (p t) < ε := by
    intro ε hε
    have he2 : Tendsto (fun n => 2 * e n) atTop (𝓝 (0 : ℝ)) := by
      simpa only [mul_zero] using hezero.const_mul 2
    obtain ⟨n, hn⟩ := (he2.eventually (Iio_mem_nhds hε)).exists
    refine ⟨τ n, hτpos n, ?_⟩
    intro j hj t ht u
    have h0 : d j < τ 0 := lt_of_lt_of_le hj (hτanti (Nat.zero_le n))
    have hng : n ≤ grade j := (hgrade j h0).2 n hj
    have he : e (grade j) ≤ e n := heanti hng
    exact lt_of_lt_of_le (hbound j t ht u) (by linarith)
  refine ⟨H, τ 0, L, hτpos 0, rfl, hleft, hright, hbottom, hcarrier,
    hρbound, hsmall, hL, ?_, ?_⟩
  · intro j hj
    change ¬(τ 0 ≤ d j ∨ j ∈ T) at hj
    exact htop j ⟨lt_of_not_ge (fun h => hj (Or.inl h)),
      fun h => hj (Or.inr h)⟩
  · intro j hj
    change τ 0 ≤ d j ∨ j ∈ T at hj
    apply hidentity j
    rintro ⟨h0, hjT⟩
    rcases hj with hj | hj
    · exact (not_lt_of_ge hj) h0
    · exact hjT hj

private theorem arbitrary_endpoint_replacement
    {x y : stablePlane} (old : Finset Blocks) (blocks : Blocks)
    (hcontact : LocallyPathConnectedSpace ↥(oldUnion old ∩ planeCell blocks))
    (ρ : ℝ) (hρ : 0 < ρ) (p : Path x y)
    (hcover : ∀ t : I, p t ∈ oldUnion old ∪ planeCell blocks) :
    ∃ (J : Type) (l r : J → I) (L : Set J) (q : Path x y)
      (G : C(I × I, stablePlane)),
      (∀ j, l j < r j) ∧ L.Finite ∧
      (∀ t, G (t, 0) = p t) ∧ (∀ t, G (t, 1) = q t) ∧
      (∀ u, G (0, u) = x) ∧ (∀ u, G (1, u) = y) ∧
      (∀ z : I × I, G z ∈ oldUnion old ∪ planeCell blocks) ∧
      (∀ z : I × I, dist (G z) (p z.1) < ρ) ∧
      (∀ t, p t ∈ oldUnion old → ∀ u, G (t, u) = p t) ∧
      (∀ t ∈ Ioo (0 : I) 1,
        (∀ j, j ∈ L → t ∉ Ioo (l j) (r j)) → q t ∈ oldUnion old) ∧
      ∀ j, j ∈ L → ∀ t ∈ Icc (l j) (r j), q t ∈ planeCell blocks := by
  classical
  obtain ⟨J, l, r, T, hlt, hdisj, hoff, hcoverI, hwhole, hend, hT⟩ :=
    arbitrary_component_family old blocks p hcover
  obtain ⟨H, τ₀, L, hτ₀, hLeq, hleft, hright, hbottom, hcarrier,
      hρbound, hsmall, hL, htop, hidentity⟩ :=
    finite_cell_fixed_shrinking_strips old blocks hcontact ρ hρ
      p l r hlt hdisj T hT hend hwhole
  obtain ⟨q, F, hpiece, hbase⟩ :=
    RauzyN4.R148SmallExcursionHomotopyPasting.exists_endpoint_fixed_excursion_homotopy
      p l r hlt hdisj H hleft hright hbottom hsmall
  let G : C(I × I, stablePlane) :=
    ⟨fun z => F (z.2, z.1), F.continuous.comp (continuous_snd.prodMk continuous_fst)⟩
  have Gpiece (j : J) (t : I) (ht : t ∈ Ioo (l j) (r j)) (u : I) :
      G (t, u) = H j (t, u) := hpiece j t ht u
  have Gbase (t : I) (ht : ∀ j, t ∉ Ioo (l j) (r j)) (u : I) :
      G (t, u) = p t := hbase t ht u
  have GfixedOld (t : I) (ht : p t ∈ oldUnion old) (u : I) :
      G (t, u) = p t := by
    apply Gbase t _ u
    intro j hj
    exact hoff j t hj ht
  have Gcarrier (z : I × I) : G z ∈ oldUnion old ∪ planeCell blocks := by
    change G (z.1, z.2) ∈ oldUnion old ∪ planeCell blocks
    by_cases hz : ∃ j : J, z.1 ∈ Ioo (l j) (r j)
    · obtain ⟨j, hj⟩ := hz
      rw [Gpiece j z.1 hj z.2]
      exact Or.inr (hcarrier j z.1 ⟨hj.1.le, hj.2.le⟩ z.2)
    · rw [Gbase z.1 (fun j hj => hz ⟨j, hj⟩) z.2]
      exact hcover z.1
  have Gclose (z : I × I) : dist (G z) (p z.1) < ρ := by
    change dist (G (z.1, z.2)) (p z.1) < ρ
    by_cases hz : ∃ j : J, z.1 ∈ Ioo (l j) (r j)
    · obtain ⟨j, hj⟩ := hz
      rw [Gpiece j z.1 hj z.2]
      exact hρbound j z.1 ⟨hj.1.le, hj.2.le⟩ z.2
    · rw [Gbase z.1 (fun j hj => hz ⟨j, hj⟩) z.2, dist_self]
      exact hρ
  have Gtop (t : I) (hi : t ∈ Ioo (0 : I) 1)
      (ht : ∀ j, j ∈ L → t ∉ Ioo (l j) (r j)) : q t ∈ oldUnion old := by
    change q.toContinuousMap t ∈ oldUnion old
    rw [← F.apply_one t]
    change G (t, 1) ∈ oldUnion old
    by_cases hz : ∃ j : J, t ∈ Ioo (l j) (r j)
    · obtain ⟨j, hj⟩ := hz
      have hjL : j ∉ L := fun hjL => ht j hjL hj
      rw [Gpiece j t hj 1]
      exact htop j hjL t ⟨hj.1.le, hj.2.le⟩
    · have hp : p t ∈ oldUnion old := by
        by_contra hp
        obtain ⟨j, hj⟩ := hcoverI t hi hp
        exact hz ⟨j, hj⟩
      rw [GfixedOld t hp 1]
      exact hp
  have Gcell (j : J) (u : I) (t : I) (ht : t ∈ Icc (l j) (r j)) :
      G (t, u) ∈ planeCell blocks := by
    have hcont : Continuous (fun t : I => G (t, u)) :=
      G.continuous.comp (continuous_id.prodMk continuous_const)
    have ho : Ioo (l j) (r j) ⊆ (fun t : I => G (t, u)) ⁻¹' planeCell blocks := by
      intro v hv
      change G (v, u) ∈ planeCell blocks
      rw [Gpiece j v hv u]
      exact hcarrier j v ⟨hv.1.le, hv.2.le⟩ u
    have hc := closure_minimal ho ((planeCell_isClosed blocks).preimage hcont)
    rw [closure_Ioo (ne_of_lt (hlt j))] at hc
    exact hc ht
  refine ⟨J, l, r, L, q, G, hlt, hL, ?_, ?_, ?_, ?_,
    Gcarrier, Gclose, GfixedOld, Gtop, ?_⟩
  · intro t
    exact F.apply_zero t
  · intro t
    exact F.apply_one t
  · intro u
    exact F.source u
  · intro u
    exact F.target u
  · intro j _ t ht
    change q.toContinuousMap t ∈ planeCell blocks
    rw [← F.apply_one t]
    exact Gcell j 1 t ht

private theorem finite_endpoint_partition (S : Finset I)
    (hzero : (0 : I) ∈ S) (hone : (1 : I) ∈ S) :
    ∃ (n : ℕ) (s : Fin (n + 2) → I),
      StrictMono s ∧ s 0 = 0 ∧ s (Fin.last (n + 1)) = 1 ∧
      range s = (S : Set I) := by
  classical
  have hne : (0 : I) ≠ 1 := by
    intro h
    exact (zero_ne_one : (0 : ℝ) ≠ 1) (congrArg Subtype.val h)
  have htwo : 2 ≤ S.card := by
    calc
      2 = ({0, 1} : Finset I).card := (Finset.card_pair hne).symm
      _ ≤ S.card := Finset.card_le_card (by
        intro t ht
        rcases Finset.mem_insert.mp ht with ht | ht
        · simpa only [ht] using hzero
        · have ht' : t = 1 := Finset.mem_singleton.mp ht
          simpa only [ht'] using hone)
  let n : ℕ := S.card - 2
  have hcard : S.card = n + 2 := (Nat.sub_add_cancel htwo).symm
  let e : Fin (n + 2) ↪o I := S.orderEmbOfFin hcard
  have hrange : range e = (S : Set I) := Finset.range_orderEmbOfFin S hcard
  have hzeroRange : (0 : I) ∈ range e := by
    rw [hrange]
    exact hzero
  have honeRange : (1 : I) ∈ range e := by
    rw [hrange]
    exact hone
  obtain ⟨kzero, hkzero⟩ := hzeroRange
  obtain ⟨kone, hkone⟩ := honeRange
  have ezero : e (0 : Fin (n + 2)) = 0 := by
    have hindex : (0 : Fin (n + 2)) ≤ kzero := Nat.zero_le _
    have h := e.strictMono.monotone hindex
    rw [hkzero] at h
    exact le_antisymm h unitInterval.nonneg'
  have eone : e (Fin.last (n + 1)) = 1 := by
    have hindex : kone ≤ Fin.last (n + 1) := by
      change (kone : ℕ) ≤ n + 1
      exact Nat.le_of_lt_succ kone.isLt
    have h := e.strictMono.monotone hindex
    rw [hkone] at h
    exact le_antisymm unitInterval.le_one' h
  exact ⟨n, e, e.strictMono, ezero, eone, hrange⟩

private theorem no_ordered_value_between {n : ℕ} (s : Fin (n + 2) → I)
    (hs : StrictMono s) (j : Fin (n + 1)) (k : Fin (n + 2)) :
    ¬(s j.castSucc < s k ∧ s k < s j.succ) := by
  rintro ⟨hleft, hright⟩
  have hkleft : j.castSucc < k := hs.lt_iff_lt.mp hleft
  have hkright : k < j.succ := hs.lt_iff_lt.mp hright
  change (j : ℕ) < (k : ℕ) at hkleft
  change (k : ℕ) < (j : ℕ) + 1 at hkright
  exact (not_lt_of_ge (Nat.succ_le_of_lt hkleft)) hkright

/- Unlike the both-endpoints-old interface, only interior parameters
need the outside-old assertion. Actual closedness recovers both endpoints
of each nontrivial adjacent interval. No terminal endpoint is discarded. -/
private theorem finite_interval_closed_segmentation_of_interior_outside
    {X J : Type*} [TopologicalSpace X] {x y : X}
    (P Ci : Set X) (hP : IsClosed P) (q : Path x y)
    (l r : J → I) (L : Set J) (hL : L.Finite)
    (hlong : ∀ j, j ∈ L → ∀ t ∈ Icc (l j) (r j), q t ∈ Ci)
    (hout : ∀ t ∈ Ioo (0 : I) 1,
      (∀ j, j ∈ L → t ∉ Ioo (l j) (r j)) → q t ∈ P) :
    ∃ (n : ℕ) (s : Fin (n + 2) → I),
      StrictMono s ∧ s 0 = 0 ∧ s (Fin.last (n + 1)) = 1 ∧
      ∀ j : Fin (n + 1),
        range (q.subpath (s j.castSucc) (s j.succ)) ⊆ P ∨
        range (q.subpath (s j.castSucc) (s j.succ)) ⊆ Ci := by
  classical
  let S : Finset I := {0, 1} ∪ hL.toFinset.image l ∪ hL.toFinset.image r
  have hzero : (0 : I) ∈ S := by simp [S]
  have hone : (1 : I) ∈ S := by simp [S]
  have hlS (j : J) (hj : j ∈ L) : l j ∈ S :=
    Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
      (Finset.mem_image.mpr ⟨j, hL.mem_toFinset.mpr hj, rfl⟩))))
  have hrS (j : J) (hj : j ∈ L) : r j ∈ S :=
    Finset.mem_union.mpr (Or.inr
      (Finset.mem_image.mpr ⟨j, hL.mem_toFinset.mpr hj, rfl⟩))
  obtain ⟨n, s, hs, hs0, hs1, hsrange⟩ := finite_endpoint_partition S hzero hone
  have hgap (j : Fin (n + 1)) (z : I) (hz : z ∈ S) :
      ¬(s j.castSucc < z ∧ z < s j.succ) := by
    have hzrange : z ∈ range s := by
      rw [hsrange]
      exact hz
    obtain ⟨k, rfl⟩ := hzrange
    exact no_ordered_value_between s hs j k
  refine ⟨n, s, hs, hs0, hs1, ?_⟩
  intro j
  have hab : s j.castSucc < s j.succ := hs j.castSucc_lt_succ
  by_cases htouch : ∃ k ∈ L, ∃ t ∈ Icc (s j.castSucc) (s j.succ),
      t ∈ Ioo (l k) (r k)
  · obtain ⟨k, hk, t, ht, ho⟩ := htouch
    have hla : l k ≤ s j.castSucc := by
      by_contra h
      have ha : s j.castSucc < l k := lt_of_not_ge h
      have hb : l k < s j.succ := lt_of_lt_of_le ho.1 ht.2
      exact hgap j (l k) (hlS k hk) ⟨ha, hb⟩
    have hbr : s j.succ ≤ r k := by
      by_contra h
      have ha : s j.castSucc < r k := lt_of_le_of_lt ht.1 ho.2
      have hb : r k < s j.succ := lt_of_not_ge h
      exact hgap j (r k) (hrS k hk) ⟨ha, hb⟩
    right
    rw [Path.range_subpath_of_le q _ _ hab.le]
    rintro z ⟨v, hv, rfl⟩
    exact hlong k hk v ⟨hla.trans hv.1, hv.2.trans hbr⟩
  · have hinside : Ioo (s j.castSucc) (s j.succ) ⊆ q ⁻¹' P := by
      intro t ht
      apply hout t ⟨lt_of_le_of_lt unitInterval.nonneg' ht.1,
        lt_of_lt_of_le ht.2 unitInterval.le_one'⟩
      intro k hk ho
      exact htouch ⟨k, hk, t, ⟨ht.1.le, ht.2.le⟩, ho⟩
    have hc := closure_minimal hinside (hP.preimage q.continuous)
    rw [closure_Ioo (ne_of_lt hab)] at hc
    left
    rw [Path.range_subpath_of_le q _ _ hab.le]
    rintro z ⟨t, ht, rfl⟩
    exact hc ht

/-- Arbitrary actual endpoints, including both terminal components and the
whole-path-in-new-cell case. The attachment's LPC is natural generic
geometry, not a component/strip/continuity/finite-partition certificate.
The entire square stays in the given open target, and every original old
parameter is fixed. All finite subpaths have complete range control. -/
theorem finite_stopping_cell_arbitrary_endpoint_open_region_segmentation
    (old : Finset Blocks) (blocks : Blocks)
    (hcontact : LocallyPathConnectedSpace
      ↥((⋃ b ∈ old, planeCell b) ∩ planeCell blocks))
    (U : Set stablePlane) (hU : IsOpen U)
    (x y : ↥((⋃ b ∈ old, planeCell b) ∪ planeCell blocks)) (γ : Path x y)
    (hγ : ∀ t : I, (γ t : stablePlane) ∈ U) :
    let P : Set stablePlane := ⋃ b ∈ old, planeCell b
    let p : Path (x : stablePlane) (y : stablePlane) := γ.map continuous_subtype_val
    ∃ ρ > 0, ∃ (q : Path (x : stablePlane) (y : stablePlane))
      (G : C(I × I, stablePlane)) (n : ℕ) (s : Fin (n + 2) → I),
      StrictMono s ∧ s 0 = 0 ∧ s (Fin.last (n + 1)) = 1 ∧
      (∀ j : Fin (n + 1),
        range (q.subpath (s j.castSucc) (s j.succ)) ⊆ P ∩ U ∨
        range (q.subpath (s j.castSucc) (s j.succ)) ⊆ planeCell blocks ∩ U) ∧
      (∀ t, G (t, 0) = p t) ∧ (∀ t, G (t, 1) = q t) ∧
      (∀ u, G (0, u) = (x : stablePlane)) ∧
      (∀ u, G (1, u) = (y : stablePlane)) ∧
      (∀ z : I × I, G z ∈ (P ∪ planeCell blocks) ∩ U) ∧
      (∀ z : I × I, dist (G z) (p z.1) < ρ) ∧
      ∀ t, p t ∈ P → ∀ u, G (t, u) = p t := by
  classical
  dsimp only
  let P : Set stablePlane := oldUnion old
  let p : Path (x : stablePlane) (y : stablePlane) := γ.map continuous_subtype_val
  have hcover (t : I) : p t ∈ P ∪ planeCell blocks := (γ t).property
  have hc : IsCompact (range p) := isCompact_range p.continuous
  have hcoverU : range p ⊆ ⋃ _ : Unit, U := by
    rintro z ⟨t, rfl⟩
    exact mem_iUnion.mpr ⟨(), hγ t⟩
  obtain ⟨ρ, hρ, hballs⟩ := lebesgue_number_lemma_of_metric
    (c := fun _ : Unit => U) hc (fun _ => hU) hcoverU
  obtain ⟨J, l, r, L, q, G, hlt, hL, hbottom, htop, hleft, hright,
      hcarrier, hclose, hfixed, hout, hlong⟩ :=
    arbitrary_endpoint_replacement old blocks hcontact ρ hρ p hcover
  have hGU (z : I × I) : G z ∈ U := by
    obtain ⟨_, hz⟩ := hballs (p z.1) ⟨z.1, rfl⟩
    exact hz (Metric.mem_ball.mpr (hclose z))
  have hqU (t : I) : q t ∈ U := by
    rw [← htop t]
    exact hGU (t, 1)
  obtain ⟨n, s, hs, hs0, hs1, hsegments⟩ :=
    finite_interval_closed_segmentation_of_interior_outside P (planeCell blocks)
      (oldUnion_closed old) q l r L hL hlong hout
  refine ⟨ρ, hρ, q, G, n, s, hs, hs0, hs1, ?_,
    hbottom, htop, hleft, hright, ?_, hclose, hfixed⟩
  · intro j
    have hsubU : range (q.subpath (s j.castSucc) (s j.succ)) ⊆ U := by
      rw [Path.range_subpath_of_le q _ _ (hs j.castSucc_lt_succ).le]
      rintro z ⟨t, _, rfl⟩
      exact hqU t
    rcases hsegments j with hP | hCi
    · exact Or.inl (fun z hz => ⟨hP hz, hsubU hz⟩)
    · exact Or.inr (fun z hz => ⟨hCi hz, hsubU hz⟩)
  · intro z
    exact ⟨hcarrier z, hGU z⟩

open R148ActualSecondMacroWholePredecessorContacts
open R148ActualSecondMacroPredecessorFiltering

/-- The complete actual predicate domain, rather than the twelve contacting
old cells, is the old carrier. Finiteness is derived from ALL StopsAt15 words,
and FD supplies the complete D/cell attachment topology internally.
This is arbitrary-endpoint two-carrier E1; a D segment is not yet segmented
into its individual complete predecessor cells. -/
theorem actual_second_full_predecessor_arbitrary_endpoint_open_region_segmentation
    (i : Fin 2) (U : Set stablePlane) (hU : IsOpen U)
    (x y : ↥(actualSecondPredecessorUnion ∪ planeCell (secondNewCell i)))
    (γ : Path x y) (hγ : ∀ t : I, (γ t : stablePlane) ∈ U) :
    let p : Path (x : stablePlane) (y : stablePlane) := γ.map continuous_subtype_val
    ∃ ρ > 0, ∃ (q : Path (x : stablePlane) (y : stablePlane))
      (G : C(I × I, stablePlane)) (n : ℕ) (s : Fin (n + 2) → I),
      StrictMono s ∧ s 0 = 0 ∧ s (Fin.last (n + 1)) = 1 ∧
      (∀ j : Fin (n + 1),
        range (q.subpath (s j.castSucc) (s j.succ)) ⊆ actualSecondPredecessorUnion ∩ U ∨
        range (q.subpath (s j.castSucc) (s j.succ)) ⊆ planeCell (secondNewCell i) ∩ U) ∧
      (∀ t, G (t, 0) = p t) ∧ (∀ t, G (t, 1) = q t) ∧
      (∀ u, G (0, u) = (x : stablePlane)) ∧
      (∀ u, G (1, u) = (y : stablePlane)) ∧
      (∀ z : I × I, G z ∈
        (actualSecondPredecessorUnion ∪ planeCell (secondNewCell i)) ∩ U) ∧
      (∀ z : I × I, dist (G z) (p z.1) < ρ) ∧
      ∀ t, p t ∈ actualSecondPredecessorUnion → ∀ u, G (t, u) = p t := by
  classical
  dsimp only
  have hD : actualSecondPredecessorDomain.Finite :=
    (stoppingWords_finite 15).subset (by intro b hb; exact hb.1)
  let old : Finset Blocks := hD.toFinset
  let P : Set stablePlane := ⋃ b ∈ old, planeCell b
  have heq : P = actualSecondPredecessorUnion := by
    ext z
    constructor
    · intro hz
      obtain ⟨b, hb, hzb⟩ := mem_iUnion₂.mp hz
      exact mem_iUnion₂.mpr ⟨b, hD.mem_toFinset.mp hb, hzb⟩
    · intro hz
      obtain ⟨b, hb, hzb⟩ := mem_iUnion₂.mp hz
      exact mem_iUnion₂.mpr ⟨b, hD.mem_toFinset.mpr hb, hzb⟩
  have hcontact : LocallyPathConnectedSpace ↥(P ∩ planeCell (secondNewCell i)) := by
    rw [heq]
    exact (RauzyN4.R148ActualSecondAttachmentSmallPaths.actual_second_cell_attachment_compact_locallyPathConnected i).2
  let e : ↥(actualSecondPredecessorUnion ∪ planeCell (secondNewCell i)) →
      ↥(P ∪ planeCell (secondNewCell i)) := fun z => ⟨z.val, by
        rw [heq]
        exact z.property⟩
  have he : Continuous e := continuous_subtype_val.subtype_mk _
  let γ' : Path (e x) (e y) := γ.map he
  have hγ' (t : I) : (γ' t : stablePlane) ∈ U := hγ t
  obtain ⟨ρ, hρ, q, G, n, s, hs, hs0, hs1, hsegments, hbottom, htop,
      hleft, hright, hcarrier, hclose, hfixed⟩ :=
    finite_stopping_cell_arbitrary_endpoint_open_region_segmentation
      old (secondNewCell i) hcontact U hU (e x) (e y) γ' hγ'
  refine ⟨ρ, hρ, q, G, n, s, hs, hs0, hs1, ?_,
    hbottom, htop, hleft, hright, ?_, hclose, ?_⟩
  · intro j
    rcases hsegments j with hP | hCi
    · left
      intro z hz
      exact ⟨heq ▸ (hP hz).1, (hP hz).2⟩
    · exact Or.inr hCi
  · intro z
    rw [← heq]
    exact hcarrier z
  · intro t ht u
    apply hfixed t _ u
    change (γ.map continuous_subtype_val) t ∈ P
    exact Eq.mp (congrArg (fun S : Set stablePlane =>
      (γ.map continuous_subtype_val) t ∈ S) heq.symm) ht

end RauzyN4.R148ArbitraryEndpointClosedSegmentation
