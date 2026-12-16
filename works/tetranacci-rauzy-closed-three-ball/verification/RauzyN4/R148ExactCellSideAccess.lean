import RauzyN4.R148CellSideLocalM0
import RauzyN4.R148PathArcExtraction
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Analysis.SpecificLimits.Basic

/-!
Exact access at a specified point of an actual Cell circle.

The side-local M0 neighborhoods give shrinking genuine paths.  Their
dyadic concatenation is constructed as a uniform Cauchy limit of continuous
finite gluings.  At zero all tails approach the specified circle point;
at each positive parameter the finite gluings eventually agree literally.
Thus the limit is a real continuous Path and its positive parameters stay
in the original side.  Actual arc extraction keeps that same carrier.

No access, chart, disk, cap, crosscut, or mesh hypothesis is an input.
This staging file is owned by the seam specialist.  Root alone performs
native validation; no Lean or build was run while producing this source.
-/

noncomputable section

open Set Topology Filter
open scoped unitInterval

namespace RauzyN4.R148ExactCellSideAccess

open R148FiniteJordanProtection R148CellSideLocalM0 R148PathArcExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000

section ShrinkingConcatenation

variable {X : Type*} [MetricSpace X]

/-- The same clock controls the domain tail and the metric tail. -/
private def dyadic (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

private theorem dyadic_pos (n : ℕ) : 0 < dyadic n :=
  pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n

private theorem dyadic_zero : dyadic 0 = 1 := by
  simp [dyadic]

private theorem dyadic_succ (n : ℕ) : dyadic (n + 1) = dyadic n / 2 := by
  simp only [dyadic, pow_succ]
  ring

private theorem dyadic_antitone : Antitone dyadic := by
  apply antitone_nat_of_succ_le
  intro n
  rw [dyadic_succ]
  have hn := dyadic_pos n
  linarith

private theorem dyadic_tendsto : Tendsto dyadic atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- Stage n has constant value u_n on its unfinished first interval.
The next genuine path is put on [d_(n+1),d_n], with its source extended
constantly to the left.  All earlier completed intervals are unchanged. -/
private def partialGlue (u : ℕ → X)
    (pieces : ∀ n : ℕ, Path (u (n + 1)) (u n)) : ℕ → unitInterval → X
  | 0 => fun _ => u 0
  | n + 1 => fun t =>
      if (t : ℝ) ≤ dyadic n then
        (pieces n).extend (((t : ℝ) - dyadic (n + 1)) / dyadic (n + 1))
      else partialGlue u pieces n t

private theorem partialGlue_zero_apply (u : ℕ → X)
    (pieces : ∀ n : ℕ, Path (u (n + 1)) (u n)) (t : unitInterval) :
    partialGlue u pieces 0 t = u 0 := rfl

private theorem partialGlue_succ_apply (u : ℕ → X)
    (pieces : ∀ n : ℕ, Path (u (n + 1)) (u n)) (n : ℕ) (t : unitInterval) :
    partialGlue u pieces (n + 1) t =
      if (t : ℝ) ≤ dyadic n then
        (pieces n).extend (((t : ℝ) - dyadic (n + 1)) / dyadic (n + 1))
      else partialGlue u pieces n t := rfl

private theorem dyadic_parameter_at_upper (n : ℕ) (t : unitInterval)
    (ht : (t : ℝ) = dyadic n) :
    ((t : ℝ) - dyadic (n + 1)) / dyadic (n + 1) = 1 := by
  apply (div_eq_iff (ne_of_gt (dyadic_pos (n + 1)))).2
  simp only [one_mul, mul_one]
  rw [ht, dyadic_succ]
  ring

private theorem partialGlue_prefix (u : ℕ → X)
    (pieces : ∀ n : ℕ, Path (u (n + 1)) (u n)) (n : ℕ)
    (t : unitInterval) (ht : (t : ℝ) ≤ dyadic n) :
    partialGlue u pieces n t = u n := by
  cases n with
  | zero => rfl
  | succ n =>
      have ht' : (t : ℝ) ≤ dyadic n :=
        ht.trans (dyadic_antitone (Nat.le_succ n))
      rw [partialGlue_succ_apply, if_pos ht']
      exact (pieces n).extend_of_le_zero
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht)
          (dyadic_pos (n + 1)).le)

/-- Continuity is proved at the actual joining parameter, not inferred
from the separate continuity of the countably many pieces. -/
private theorem partialGlue_continuous (u : ℕ → X)
    (pieces : ∀ n : ℕ, Path (u (n + 1)) (u n)) (n : ℕ) :
    Continuous (partialGlue u pieces n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
      have hleft : Continuous (fun t : unitInterval =>
          (pieces n).extend (((t : ℝ) - dyadic (n + 1)) / dyadic (n + 1))) :=
        (pieces n).continuous_extend.comp (by fun_prop)
      rw [show partialGlue u pieces (n + 1) = (fun t : unitInterval =>
        if (t : ℝ) ≤ dyadic n then
          (pieces n).extend (((t : ℝ) - dyadic (n + 1)) / dyadic (n + 1))
        else partialGlue u pieces n t) from rfl]
      apply hleft.if_le ih continuous_subtype_val continuous_const
      intro t ht
      rw [dyadic_parameter_at_upper n t ht, (pieces n).extend_one,
        partialGlue_prefix u pieces n t ht.le]

/-- A completed interval is already fixed at all later finite stages,
including its joining endpoint. -/
private theorem partialGlue_step_stable (u : ℕ → X)
    (pieces : ∀ n : ℕ, Path (u (n + 1)) (u n)) (n : ℕ)
    (t : unitInterval) (ht : dyadic n ≤ (t : ℝ)) :
    partialGlue u pieces (n + 1) t = partialGlue u pieces n t := by
  by_cases ht' : (t : ℝ) ≤ dyadic n
  · have he : (t : ℝ) = dyadic n := le_antisymm ht' ht
    rw [partialGlue_succ_apply, if_pos ht', dyadic_parameter_at_upper n t he,
      (pieces n).extend_one, partialGlue_prefix u pieces n t ht']
  · rw [partialGlue_succ_apply, if_neg ht']

private theorem partialGlue_stable (u : ℕ → X)
    (pieces : ∀ n : ℕ, Path (u (n + 1)) (u n)) (m n : ℕ) (hmn : m ≤ n)
    (t : unitInterval) (ht : dyadic m ≤ (t : ℝ)) :
    partialGlue u pieces n t = partialGlue u pieces m t := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
      exact (partialGlue_step_stable u pieces n t
        ((dyadic_antitone hmn).trans ht)).trans ih

private theorem path_extend_property {a b : X} (γ : Path a b)
    (Q : X → Prop) (hQ : ∀ t : unitInterval, Q (γ t)) (r : ℝ) :
    Q (γ.extend r) := by
  have hr : γ.extend r ∈ range γ := by
    rw [← γ.extend_range]
    exact mem_range_self r
  obtain ⟨t,ht⟩ := hr
  exact ht ▸ hQ t

private theorem partialGlue_mem (S : Set X) (u : ℕ → X)
    (pieces : ∀ n : ℕ, Path (u (n + 1)) (u n))
    (hS : ∀ n : ℕ, ∀ t : unitInterval, pieces n t ∈ S)
    (n : ℕ) (t : unitInterval) : partialGlue u pieces n t ∈ S := by
  induction n with
  | zero =>
      simpa only [partialGlue_zero_apply, (pieces 0).target] using hS 0 1
  | succ n ih =>
      rw [partialGlue_succ_apply]
      split_ifs
      · exact path_extend_property (pieces n) (fun x => x ∈ S) (hS n) _
      · exact ih

/-- All unfinished tails lie in the requested metric ball, uniformly in
the finite stage and in the parameter.  Endpoint convergence alone would
not suffice for the infinite concatenation. -/
private theorem partialGlue_tail_bound (p : X) (u : ℕ → X)
    (pieces : ∀ n : ℕ, Path (u (n + 1)) (u n))
    (hball : ∀ n : ℕ, ∀ t : unitInterval, dist (pieces n t) p < dyadic n)
    (n k : ℕ) (hkn : k ≤ n) (t : unitInterval)
    (ht : (t : ℝ) ≤ dyadic k) :
    dist (partialGlue u pieces n t) p < dyadic k := by
  have hu (j : ℕ) : dist (u j) p < dyadic j := by
    simpa only [(pieces j).target] using hball j 1
  induction n generalizing k with
  | zero =>
      have hk : k = 0 := by omega
      subst k
      exact hu 0
  | succ n ih =>
      by_cases hkn' : k ≤ n
      · rw [partialGlue_succ_apply]
        split_ifs with ht'
        · have hb := path_extend_property (pieces n)
            (fun x => dist x p < dyadic n) (hball n)
            (((t : ℝ) - dyadic (n + 1)) / dyadic (n + 1))
          exact hb.trans_le (dyadic_antitone hkn')
        · exact ih k hkn' ht
      · have hk : k = n + 1 := by omega
        subst k
        rw [partialGlue_prefix u pieces (n + 1) t ht]
        exact hu (n + 1)

private def partialMap (u : ℕ → X)
    (pieces : ∀ n : ℕ, Path (u (n + 1)) (u n)) (n : ℕ) :
    C(unitInterval,X) :=
  ⟨partialGlue u pieces n, partialGlue_continuous u pieces n⟩

private theorem partialMap_dist_bound (p : X) (u : ℕ → X)
    (pieces : ∀ n : ℕ, Path (u (n + 1)) (u n))
    (hball : ∀ n : ℕ, ∀ t : unitInterval, dist (pieces n t) p < dyadic n)
    (m n : ℕ) (hmn : m ≤ n) :
    dist (partialMap u pieces m) (partialMap u pieces n) ≤ 2 * dyadic m := by
  apply ContinuousMap.dist_le_iff_of_nonempty.mpr
  intro t
  change dist (partialGlue u pieces m t) (partialGlue u pieces n t) ≤ _
  by_cases ht : (t : ℝ) ≤ dyadic m
  · have hm := partialGlue_tail_bound p u pieces hball m m le_rfl t ht
    have hn := partialGlue_tail_bound p u pieces hball n m hmn t ht
    calc
      dist (partialGlue u pieces m t) (partialGlue u pieces n t)
          ≤ dist (partialGlue u pieces m t) p + dist p (partialGlue u pieces n t) :=
        dist_triangle _ _ _
      _ ≤ dyadic m + dyadic m :=
        add_le_add hm.le (by simpa only [dist_comm] using hn.le)
      _ = 2 * dyadic m := by ring
  · rw [partialGlue_stable u pieces m n hmn t (le_of_not_ge ht)]
    simp only [dist_self]
    exact (mul_pos (by norm_num : (0 : ℝ) < 2) (dyadic_pos m)).le

/-- Construct the real infinite concatenation as a continuous-map limit.
The positive-time side conclusion uses exact stabilization, so no claim
that the open side is closed under uniform limits is involved. -/
private theorem exists_shrinking_concatenation [CompleteSpace X]
    (S : Set X) (p : X) (u : ℕ → X)
    (pieces : ∀ n : ℕ, Path (u (n + 1)) (u n))
    (hS : ∀ n : ℕ, ∀ t : unitInterval, pieces n t ∈ S)
    (hball : ∀ n : ℕ, ∀ t : unitInterval, dist (pieces n t) p < dyadic n) :
    ∃ γ : Path p (u 0), ∀ t : unitInterval, t ≠ 0 → γ t ∈ S := by
  letI : CompleteSpace C(unitInterval,X) :=
    (ContinuousMap.isometryEquivBoundedOfCompact unitInterval X).completeSpace
  have hlim : Tendsto (fun n : ℕ => 2 * dyadic n) atTop (𝓝 0) := by
    simpa using dyadic_tendsto.const_mul (2 : ℝ)
  have hc : CauchySeq (partialMap u pieces) :=
    cauchySeq_of_le_tendsto_0' (fun n => 2 * dyadic n)
      (fun m n hmn => partialMap_dist_bound p u pieces hball m n hmn) hlim
  obtain ⟨f,hf⟩ := cauchySeq_tendsto_of_complete hc
  have heval (t : unitInterval) :
      Tendsto (fun n : ℕ => partialGlue u pieces n t) atTop (𝓝 (f t)) :=
    (continuous_eval_const t).continuousAt.tendsto.comp hf
  have hu (n : ℕ) : dist (u n) p < dyadic n := by
    simpa only [(pieces n).target] using hball n 1
  have hup : Tendsto u atTop (𝓝 p) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [dyadic_tendsto.eventually (Iio_mem_nhds hε)] with n hn
    exact (hu n).trans hn
  have hf0 : f 0 = p := by
    have h0 : Tendsto u atTop (𝓝 (f 0)) := by
      convert heval 0 using 1
      funext n
      exact (partialGlue_prefix u pieces n 0 (dyadic_pos n).le).symm
    exact tendsto_nhds_unique h0 hup
  have hf1 : f 1 = u 0 := by
    have hconst : Tendsto (fun n : ℕ => partialGlue u pieces n 1)
        atTop (𝓝 (u 0)) := by
      apply tendsto_const_nhds.congr'
      apply Eventually.of_forall
      intro n
      exact (partialGlue_stable u pieces 0 n (Nat.zero_le n) 1
        (by rw [dyadic_zero]; exact le_rfl)).symm
    exact tendsto_nhds_unique (heval 1) hconst
  let γ : Path p (u 0) := {
    toFun := f
    continuous_toFun := f.continuous
    source' := hf0
    target' := hf1 }
  refine ⟨γ,?_⟩
  intro t ht
  have htpos : 0 < (t : ℝ) :=
    lt_of_le_of_ne t.property.1 (fun he => ht (Subtype.ext he.symm))
  obtain ⟨n,hn⟩ := (dyadic_tendsto.eventually (Iio_mem_nhds htpos)).exists
  have hconst : Tendsto (fun m : ℕ => partialGlue u pieces m t)
      atTop (𝓝 (partialGlue u pieces n t)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with m hm
    exact (partialGlue_stable u pieces n m hm t hn.le).symm
  have he : f t = partialGlue u pieces n t :=
    tendsto_nhds_unique (heval t) hconst
  change f t ∈ S
  rw [he]
  exact partialGlue_mem S u pieces hS n t

end ShrinkingConcatenation

/-- Exact access path to the inside, starting at the specified original
circle point p and staying wholly in the supplied open neighborhood. -/
theorem exists_inside_access_path (P : Cell) (p : BoundarySpace)
    (hp : p ∈ range P.circle) (W : Set BoundarySpace)
    (hW : IsOpen W) (hpW : p ∈ W) :
    ∃ y : BoundarySpace, y ∈ P.inside ∧ ∃ γ : Path p y,
      range γ ⊆ W ∧
      (∀ t : unitInterval, t ≠ 0 → γ t ∈ P.inside) ∧
      range γ ∩ range P.circle = {p} := by
  classical
  letI := boundarySpace_compactSpace
  let Wn (n : ℕ) : Set BoundarySpace := W ∩ Metric.ball p (dyadic n)
  have hWn (n : ℕ) : IsOpen (Wn n) := hW.inter Metric.isOpen_ball
  have hpWn (n : ℕ) : p ∈ Wn n := by
    exact ⟨hpW,by simpa only [Metric.mem_ball,dist_self] using dyadic_pos n⟩
  have hc (n : ℕ) : ∃ A : Set BoundarySpace,
      IsOpen A ∧ p ∈ A ∧ A ⊆ Wn n ∧
        ∀ x y : BoundarySpace, x ∈ P.inside ∩ A → y ∈ P.inside ∩ A →
          JoinedIn (P.inside ∩ Wn n) x y :=
    exists_inside_controlled_neighborhood P p hp (Wn n) (hWn n) (hpWn n)
  choose A hA hpA hAW hjoin using hc
  let B (n : ℕ) : Set BoundarySpace := ⋂ k ∈ Finset.range (n + 1), A k
  have hB (n : ℕ) : IsOpen (B n) :=
    isOpen_biInter_finset (fun k _ => hA k)
  have hpB (n : ℕ) : p ∈ B n :=
    mem_iInter₂.mpr (fun k _ => hpA k)
  have hxexists (n : ℕ) : ∃ x : BoundarySpace, x ∈ B n ∧ x ∈ P.inside :=
    exists_inside_point_in_open_neighborhood P hp (B n) (hB n) (hpB n)
  choose x hxB hxI using hxexists
  have hxA (n k : ℕ) (hkn : k ≤ n) : x n ∈ A k :=
    mem_iInter₂.mp (hxB n) k (Finset.mem_range.mpr (by omega))
  have hpaths (n : ℕ) : JoinedIn (P.inside ∩ Wn n) (x (n + 1)) (x n) :=
    hjoin n (x (n + 1)) (x n)
      ⟨hxI (n + 1),hxA (n + 1) n (by omega)⟩ ⟨hxI n,hxA n n le_rfl⟩
  let pieces (n : ℕ) : Path (x (n + 1)) (x n) := (hpaths n).somePath
  have hpieces (n : ℕ) (t : unitInterval) :
      pieces n t ∈ P.inside ∩ Wn n :=
    (hpaths n).somePath_mem t
  have hS (n : ℕ) (t : unitInterval) : pieces n t ∈ P.inside ∩ W :=
    ⟨(hpieces n t).1,(hpieces n t).2.1⟩
  have hball (n : ℕ) (t : unitInterval) :
      dist (pieces n t) p < dyadic n :=
    (hpieces n t).2.2
  obtain ⟨γ,hγ⟩ := exists_shrinking_concatenation (P.inside ∩ W) p x pieces hS hball
  have hγW : range γ ⊆ W := by
    rintro z ⟨t,rfl⟩
    by_cases ht : t = 0
    · simpa only [ht,γ.source] using hpW
    · exact (hγ t ht).2
  have hγI : ∀ t : unitInterval, t ≠ 0 → γ t ∈ P.inside :=
    fun t ht => (hγ t ht).1
  have hmeet : range γ ∩ range P.circle = {p} := by
    ext z
    constructor
    · rintro ⟨⟨t,rfl⟩,hz⟩
      by_cases ht : t = 0
      · simpa only [ht,γ.source,mem_singleton_iff]
      · exact False.elim (inside_subset_circle_compl P (hγI t ht) hz)
    · intro hz
      have he : z = p := mem_singleton_iff.mp hz
      subst z
      exact ⟨⟨0,γ.source⟩,hp⟩
  exact ⟨x 0,hxI 0,γ,hγW,hγI,hmeet⟩

/-- Remove returns from the constructed actual path.  Its entire carrier
stays in W and only the specified endpoint meets the original circle. -/
theorem exists_inside_access_arc (P : Cell) (p : BoundarySpace)
    (hp : p ∈ range P.circle) (W : Set BoundarySpace)
    (hW : IsOpen W) (hpW : p ∈ W) :
    ∃ y : BoundarySpace, y ∈ P.inside ∧ ∃ η : Path p y,
      IsClosedEmbedding η ∧ range η ⊆ W ∧
      (∀ t : unitInterval, t ≠ 0 → η t ∈ P.inside) ∧
      range η ∩ range P.circle = {p} := by
  obtain ⟨y,hy,γ,hγW,hγI,hγmeet⟩ := exists_inside_access_path P p hp W hW hpW
  have hpy : p ≠ y := by
    intro he
    exact inside_subset_circle_compl P hy (he ▸ hp)
  obtain ⟨η,hη,hηγ⟩ := exists_embedded_path γ hpy
  have hηI (t : unitInterval) (ht : t ≠ 0) : η t ∈ P.inside := by
    obtain ⟨s,hs⟩ := hηγ (mem_range_self t)
    have hs0 : s ≠ 0 := by
      intro he
      have htp : η t = η 0 := by simpa only [he,γ.source,η.source] using hs.symm
      exact ht (hη.injective htp)
    exact hs ▸ hγI s hs0
  have hmeet : range η ∩ range P.circle = {p} := by
    apply Subset.antisymm
    · exact (inter_subset_inter_left _ hηγ).trans hγmeet.subset
    · intro z hz
      have he : z = p := mem_singleton_iff.mp hz
      subst z
      exact ⟨⟨0,η.source⟩,hp⟩
  exact ⟨y,hy,η,hη,hηγ.trans hγW,hηI,hmeet⟩

/-- The symmetric actual Cell record; no new geometric property. -/
private def swapCell (P : Cell) : Cell where
  circle := P.circle
  embedded := P.embedded
  inside := P.outside
  outside := P.inside
  inside_open := P.outside_open
  outside_open := P.inside_open
  inside_pathConnected := P.outside_pathConnected
  outside_pathConnected := P.inside_pathConnected
  sides_disjoint := P.sides_disjoint.symm
  sides_cover := by rw [union_comm]; exact P.sides_cover
  inside_frontier := P.outside_frontier
  outside_frontier := P.inside_frontier
  inside_closure := P.outside_closure
  outside_closure := P.inside_closure

theorem exists_outside_access_path (P : Cell) (p : BoundarySpace)
    (hp : p ∈ range P.circle) (W : Set BoundarySpace)
    (hW : IsOpen W) (hpW : p ∈ W) :
    ∃ y : BoundarySpace, y ∈ P.outside ∧ ∃ γ : Path p y,
      range γ ⊆ W ∧
      (∀ t : unitInterval, t ≠ 0 → γ t ∈ P.outside) ∧
      range γ ∩ range P.circle = {p} :=
  exists_inside_access_path (swapCell P) p hp W hW hpW

theorem exists_outside_access_arc (P : Cell) (p : BoundarySpace)
    (hp : p ∈ range P.circle) (W : Set BoundarySpace)
    (hW : IsOpen W) (hpW : p ∈ W) :
    ∃ y : BoundarySpace, y ∈ P.outside ∧ ∃ η : Path p y,
      IsClosedEmbedding η ∧ range η ⊆ W ∧
      (∀ t : unitInterval, t ≠ 0 → η t ∈ P.outside) ∧
      range η ∩ range P.circle = {p} :=
  exists_inside_access_arc (swapCell P) p hp W hW hpW

end RauzyN4.R148ExactCellSideAccess
