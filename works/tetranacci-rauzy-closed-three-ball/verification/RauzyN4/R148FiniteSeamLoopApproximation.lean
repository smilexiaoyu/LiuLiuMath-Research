import RauzyN4.R148FiniteSeamConnectors
import RauzyN4.R148ProtectedFreeLoops
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Topology.Order.OrderClosed

/-!
Finite-seam approximation of an actual closed loop in the SAME open set.

A Lebesgue number for the actual connector neighborhoods on the original
parameter interval gives a uniform time subdivision.  Genuine connector
paths are glued on those literal time intervals.  Thus the new loop is
uniformly close with the original parametrization, not merely after an
unspecified reparametrization.  Its compact carrier has finite IMAGE
intersection with the old seams.  The interval-to-circle surjection then
gives the actual circle sup-metric estimate, and the existing original ANR
homotopy radius supplies a homotopy of the two circle maps inside H.

No finite-approximation, connector, chart, mesh, or circle-partition
hypothesis is an input.  Root alone performs native validation of this
new staging file; no native write, Lean/build, or lease was used.
-/

noncomputable section

open Set Topology
open DifferentialGeometry.Topology
open scoped unitInterval

namespace RauzyN4.R148FiniteSeamLoopApproximation

open R148FiniteJordanProtection R148JordanRefinementTree R148ProtectedFreeLoops
open R148FiniteSeamConnectors R148BoundaryUniformHomotopy

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

/-- Actual ambient projection of the original closed interval loop. -/
def ambientLoop {H : Set BoundarySpace} (f : ClosedLoop H) : ClosedLoop BoundarySpace :=
  map (⟨Subtype.val,continuous_subtype_val⟩ : C(H,BoundarySpace)) f

/-- The actual whole compact carrier, in BoundarySpace. -/
def loopCarrier {H : Set BoundarySpace} (f : ClosedLoop H) : Set BoundarySpace :=
  range (ambientLoop f).val

private theorem ambient_toCircle_apply {H : Set BoundarySpace}
    (f : ClosedLoop H) (z : loopCircle) :
    toCircle (ambientLoop f) z = (toCircle f z).val := by
  exact congrArg (fun g : C(loopCircle,BoundarySpace) => g z)
    (toCircle_map (⟨Subtype.val,continuous_subtype_val⟩ : C(H,BoundarySpace)) f)

section FiniteTimeGluing

variable {X : Type*} [TopologicalSpace X]

private def grid (d : ℝ) (n : ℕ) : ℝ := (n : ℝ) * d

private theorem grid_zero (d : ℝ) : grid d 0 = 0 := by simp [grid]

private theorem grid_succ (d : ℝ) (n : ℕ) : grid d (n + 1) = grid d n + d := by
  simp only [grid,Nat.cast_add,Nat.cast_one]
  ring

private theorem grid_mono {d : ℝ} (hd : 0 ≤ d) : Monotone (grid d) := by
  intro m n hmn
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) hd

private theorem grid_nonneg {d : ℝ} (hd : 0 ≤ d) (n : ℕ) : 0 ≤ grid d n :=
  mul_nonneg (Nat.cast_nonneg n) hd

/-- Stage n glues precisely the first n paths, extending the first and
last endpoint constantly outside [0,n*d]. -/
private def finiteGlue (d : ℝ) (u : ℕ → X)
    (pieces : ∀ i : ℕ, Path (u i) (u (i + 1))) : ℕ → ℝ → X
  | 0 => fun _ => u 0
  | n + 1 => fun t => if t ≤ grid d n then finiteGlue d u pieces n t
      else (pieces n).extend ((t - grid d n) / d)

private theorem finiteGlue_succ_apply (d : ℝ) (u : ℕ → X)
    (pieces : ∀ i : ℕ, Path (u i) (u (i + 1))) (n : ℕ) (t : ℝ) :
    finiteGlue d u pieces (n + 1) t =
      if t ≤ grid d n then finiteGlue d u pieces n t
      else (pieces n).extend ((t - grid d n) / d) := rfl

private theorem finiteGlue_tail {d : ℝ} (hd : 0 < d) (u : ℕ → X)
    (pieces : ∀ i : ℕ, Path (u i) (u (i + 1))) (n : ℕ)
    (t : ℝ) (ht : grid d n ≤ t) : finiteGlue d u pieces n t = u n := by
  cases n with
  | zero => rfl
  | succ n =>
      have ht' : ¬ t ≤ grid d n := by
        rw [grid_succ] at ht
        linarith
      rw [finiteGlue_succ_apply,if_neg ht']
      apply (pieces n).extend_of_one_le
      apply (le_div_iff₀ hd).2
      rw [grid_succ] at ht
      linarith

private theorem finiteGlue_head {d : ℝ} (hd : 0 < d) (u : ℕ → X)
    (pieces : ∀ i : ℕ, Path (u i) (u (i + 1))) (n : ℕ)
    (t : ℝ) (ht : t ≤ 0) : finiteGlue d u pieces n t = u 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [finiteGlue_succ_apply,if_pos (ht.trans (grid_nonneg hd.le n))]
      exact ih

private theorem finiteGlue_continuous {d : ℝ} (hd : 0 < d) (u : ℕ → X)
    (pieces : ∀ i : ℕ, Path (u i) (u (i + 1))) (n : ℕ) :
    Continuous (finiteGlue d u pieces n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
      have hright : Continuous (fun t : ℝ => (pieces n).extend ((t - grid d n) / d)) :=
        (pieces n).continuous_extend.comp (by fun_prop)
      change Continuous (fun t : ℝ => if t ≤ grid d n then finiteGlue d u pieces n t
        else (pieces n).extend ((t - grid d n) / d))
      apply ih.if_le hright continuous_id continuous_const
      intro t ht
      change t = grid d n at ht
      rw [finiteGlue_tail hd u pieces n t ht.ge,ht,sub_self,zero_div,
        (pieces n).extend_zero]

private theorem finiteGlue_stable {d : ℝ} (hd : 0 < d) (u : ℕ → X)
    (pieces : ∀ i : ℕ, Path (u i) (u (i + 1))) (m n : ℕ) (hmn : m ≤ n)
    (t : ℝ) (ht : t ≤ grid d m) :
    finiteGlue d u pieces n t = finiteGlue d u pieces m t := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
      rw [finiteGlue_succ_apply,if_pos (ht.trans (grid_mono hd.le hmn))]
      exact ih

/-- Literal time correspondence on every uniform subdivision interval. -/
private theorem finiteGlue_on_piece {d : ℝ} (hd : 0 < d) (u : ℕ → X)
    (pieces : ∀ i : ℕ, Path (u i) (u (i + 1))) (N i : ℕ) (hi : i < N)
    (t : ℝ) (ht : t ∈ Icc (grid d i) (grid d (i + 1))) :
    finiteGlue d u pieces N t = (pieces i).extend ((t - grid d i) / d) := by
  rw [finiteGlue_stable hd u pieces (i + 1) N (by omega) t ht.2,
    finiteGlue_succ_apply]
  by_cases hti : t ≤ grid d i
  · rw [if_pos hti,finiteGlue_tail hd u pieces i t ht.1]
    have he : t = grid d i := le_antisymm hti ht.1
    rw [he,sub_self,zero_div,(pieces i).extend_zero]
  · rw [if_neg hti]

private theorem path_extend_mem_range {a b : X} (γ : Path a b) (t : ℝ) :
    γ.extend t ∈ range γ := by
  rw [← γ.extend_range]
  exact mem_range_self t

private theorem finiteGlue_mem {d : ℝ} (u : ℕ → X)
    (pieces : ∀ i : ℕ, Path (u i) (u (i + 1))) (S : Set X)
    (hu : u 0 ∈ S) (hpieces : ∀ i : ℕ, range (pieces i) ⊆ S)
    (n : ℕ) (t : ℝ) : finiteGlue d u pieces n t ∈ S := by
  induction n with
  | zero => exact hu
  | succ n ih =>
      rw [finiteGlue_succ_apply]
      split_ifs
      · exact ih
      · exact hpieces n (path_extend_mem_range (pieces n) _)

private theorem finiteGlue_range_succ (d : ℝ) (u : ℕ → X)
    (pieces : ∀ i : ℕ, Path (u i) (u (i + 1))) (n : ℕ) :
    range (finiteGlue d u pieces (n + 1)) ⊆
      range (finiteGlue d u pieces n) ∪ range (pieces n) := by
  rintro z ⟨t,rfl⟩
  rw [finiteGlue_succ_apply]
  split_ifs
  · exact Or.inl (mem_range_self t)
  · exact Or.inr (path_extend_mem_range (pieces n) _)

private theorem finiteGlue_finite_intersection (d : ℝ) (u : ℕ → X)
    (pieces : ∀ i : ℕ, Path (u i) (u (i + 1))) (K : Set X)
    (hpieces : ∀ i : ℕ, (range (pieces i) ∩ K).Finite) (n : ℕ) :
    (range (finiteGlue d u pieces n) ∩ K).Finite := by
  induction n with
  | zero =>
      change (range (fun _ : ℝ => u 0) ∩ K).Finite
      rw [range_const]
      exact (finite_singleton (u 0)).inter_of_left K
  | succ n ih =>
      apply (ih.union (hpieces n)).subset
      rintro z ⟨hz,hzK⟩
      rcases finiteGlue_range_succ d u pieces n hz with hz | hz
      · exact Or.inl ⟨hz,hzK⟩
      · exact Or.inr ⟨hz,hzK⟩

/-- Finite uniform intervals cover the whole parameter interval, including
both identified circle endpoints.  No floor-function choice is hidden. -/
private theorem grid_interval_cover {d : ℝ} (hd : 0 < d) (n : ℕ)
    (t : ℝ) (ht : t ∈ Icc 0 (grid d (n + 1))) :
    ∃ i : ℕ, i < n + 1 ∧ t ∈ Icc (grid d i) (grid d (i + 1)) := by
  induction n generalizing t with
  | zero => exact ⟨0,by omega,by simpa only [grid_zero] using ht⟩
  | succ n ih =>
      by_cases ht' : t ≤ grid d (n + 1)
      · obtain ⟨i,hi,hit⟩ := ih t ⟨ht.1,ht'⟩
        exact ⟨i,by omega,hit⟩
      · exact ⟨n + 1,by omega,⟨(le_of_not_ge ht'),ht.2⟩⟩

end FiniteTimeGluing

/-- Approximate with the actual circle parametrization uniformly in the
ambient metric, retaining a whole compact carrier in H and finite image
intersection with the complete old seam set. -/
theorem exists_uniform_finite_seam_loop_approximation {P : Cell} (T : Refinement P)
    (H : Set BoundarySpace) (hH : IsOpen H) (initial : ClosedLoop H)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ approximate : ClosedLoop H,
      dist (toCircle (ambientLoop approximate)) (toCircle (ambientLoop initial)) < ε ∧
      IsCompact (loopCarrier approximate) ∧ loopCarrier approximate ⊆ H ∧
      (loopCarrier approximate ∩ T.seams).Finite := by
  classical
  let f := ambientLoop initial
  let original := asPath f
  let W (r : unitInterval) : Set BoundarySpace :=
    H ∩ Metric.ball (f.val r) (ε / 3)
  have hW (r : unitInterval) : IsOpen (W r) := hH.inter Metric.isOpen_ball
  have hrW (r : unitInterval) : f.val r ∈ W r :=
    ⟨(initial.val r).property,by
      simpa only [Metric.mem_ball,dist_self] using (by linarith : 0 < ε / 3)⟩
  choose L hL hrL hLW hconnect using
    (fun r : unitInterval => exists_finite_seam_connector_neighborhood T
      (f.val r) (W r) (hW r) (hrW r))
  have hcover : (univ : Set unitInterval) ⊆ ⋃ r : unitInterval, f.val ⁻¹' L r := by
    intro t _
    exact mem_iUnion.mpr ⟨t,hrL t⟩
  obtain ⟨δ,hδ,hballs⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun r : unitInterval => (hL r).preimage f.val.continuous) hcover
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hδ
  let N : ℕ := m + 1
  let d : ℝ := 1 / (N : ℝ)
  have hN : 0 < N := by simp [N]
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hd : 0 < d := one_div_pos.mpr hNR
  have hdδ : d < δ := by simpa only [d,N,Nat.cast_add,Nat.cast_one] using hm
  have hgridN : grid d N = 1 := by
    change (N : ℝ) * (1 / (N : ℝ)) = 1
    field_simp [ne_of_gt hNR]
  let u (i : ℕ) : BoundarySpace := original.extend (grid d i)
  have hu0 : u 0 = f.val 0 := by
    rw [show u 0 = original.extend (grid d 0) from rfl,grid_zero,original.extend_zero]
  have huH : u 0 ∈ H := by rw [hu0]; exact (initial.val 0).property
  have hu_after (i : ℕ) (hi : N ≤ i) : u i = u 0 := by
    change original.extend (grid d i) = original.extend (grid d 0)
    rw [grid_zero,original.extend_zero]
    exact original.extend_of_one_le
      (hgridN ▸ grid_mono hd.le hi)
  have piece_exists (i : ℕ) :
      ∃ γ : Path (u i) (u (i + 1)), range γ ⊆ H ∧
        (range γ ∩ T.seams).Finite ∧
        (i < N → ∀ t : unitInterval,
          (t : ℝ) ∈ Icc (grid d i) (grid d (i + 1)) →
          dist (γ.extend (((t : ℝ) - grid d i) / d)) (f.val t) < ε) := by
    by_cases hi : i < N
    · have hiN : i ≤ N := by omega
      have hi1N : i + 1 ≤ N := by omega
      have hgi : grid d i ∈ Icc (0 : ℝ) 1 :=
        ⟨grid_nonneg hd.le i,by rw [← hgridN]; exact grid_mono hd.le hiN⟩
      have hgi1 : grid d (i + 1) ∈ Icc (0 : ℝ) 1 :=
        ⟨grid_nonneg hd.le (i + 1),by rw [← hgridN]; exact grid_mono hd.le hi1N⟩
      let a : unitInterval := ⟨grid d i,hgi⟩
      let b : unitInterval := ⟨grid d (i + 1),hgi1⟩
      obtain ⟨r,hr⟩ := hballs a (mem_univ a)
      have interval_in_L (t : unitInterval)
          (ht : (t : ℝ) ∈ Icc (grid d i) (grid d (i + 1))) : f.val t ∈ L r := by
        apply hr
        change dist (t : ℝ) (grid d i) < δ
        rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
        have ht' := ht.2
        rw [grid_succ] at ht'
        exact (show (t : ℝ) - grid d i ≤ d by linarith).trans_lt hdδ
      have hau : u i = f.val a := by
        exact original.extend_extends' a
      have hbu : u (i + 1) = f.val b := by
        exact original.extend_extends' b
      have haL : u i ∈ L r := by
        rw [hau]
        exact interval_in_L a ⟨le_rfl,grid_mono hd.le (Nat.le_succ i)⟩
      have hbL : u (i + 1) ∈ L r := by
        rw [hbu]
        exact interval_in_L b ⟨grid_mono hd.le (Nat.le_succ i),le_rfl⟩
      obtain ⟨γ,hγW,hγseam⟩ := hconnect r (u i) (u (i + 1)) haL hbL
      have hfinite : (range γ ∩ T.seams).Finite :=
        (((finite_singleton (u (i + 1))).insert (f.val r)).insert (u i)).subset hγseam
      refine ⟨γ,hγW.trans inter_subset_left,hfinite,?_⟩
      intro _ t ht
      have hnear : dist (γ.extend (((t : ℝ) - grid d i) / d)) (f.val r) < ε / 3 :=
        (hγW (path_extend_mem_range γ _)).2
      have hprior : dist (f.val t) (f.val r) < ε / 3 :=
        (hLW r (interval_in_L t ht)).2
      have htri := dist_triangle (γ.extend (((t : ℝ) - grid d i) / d)) (f.val r) (f.val t)
      rw [dist_comm (f.val r) (f.val t)] at htri
      linarith
    · have hiN : N ≤ i := by omega
      let γ : Path (u i) (u (i + 1)) :=
        (Path.refl (u 0)).cast (hu_after i hiN) (hu_after (i + 1) (by omega))
      have hrange : range γ = {u 0} := Path.refl_range
      refine ⟨γ,?_,?_,?_⟩
      · rw [hrange]
        exact singleton_subset_iff.mpr huH
      · rw [hrange]
        exact (finite_singleton (u 0)).inter_of_left T.seams
      · intro hi'
        exact False.elim (hi hi')
  choose pieces hpiecesH hpiecesFinite hpiecesClose using piece_exists
  have hglueH : ∀ t : ℝ, finiteGlue d u pieces N t ∈ H :=
    fun t => finiteGlue_mem u pieces H huH hpiecesH N t
  let γ : Path (u 0) (u 0) := {
    toFun t := finiteGlue d u pieces N (t : ℝ)
    continuous_toFun := (finiteGlue_continuous hd u pieces N).comp continuous_subtype_val
    source' := finiteGlue_head hd u pieces N 0 le_rfl
    target' := (finiteGlue_tail hd u pieces N 1 hgridN.le).trans (hu_after N le_rfl) }
  have hγH : range γ ⊆ H := by
    rintro z ⟨t,rfl⟩
    exact hglueH t
  let approximate : ClosedLoop H := ⟨{
    toFun t := ⟨γ t,hglueH t⟩
    continuous_toFun := γ.continuous.subtype_mk _ },
    Subtype.ext (γ.source.trans γ.target.symm)⟩
  have hcarrier : loopCarrier approximate = range γ := rfl
  have hintervalClose (t : unitInterval) : dist (γ t) (f.val t) < ε := by
    obtain ⟨i,hi,hit⟩ := grid_interval_cover hd m (t : ℝ)
      (by change (t : ℝ) ∈ Icc 0 (grid d N); rw [hgridN]; exact t.property)
    change dist (finiteGlue d u pieces N (t : ℝ)) (f.val t) < ε
    rw [finiteGlue_on_piece hd u pieces N i hi (t : ℝ) hit]
    exact hpiecesClose i hi t hit
  have hcircleClose :
      dist (toCircle (ambientLoop approximate)) (toCircle (ambientLoop initial)) < ε := by
    apply ContinuousMap.dist_lt_iff_of_nonempty.mpr
    intro z
    obtain ⟨t,rfl⟩ := unitInterval_to_loopCircle_surjective z
    rw [toCircle_coe,toCircle_coe]
    exact hintervalClose t
  have hfinite : (loopCarrier approximate ∩ T.seams).Finite := by
    rw [hcarrier]
    apply (finiteGlue_finite_intersection d u pieces T.seams hpiecesFinite N).subset
    rintro z ⟨⟨t,rfl⟩,hz⟩
    exact ⟨⟨(t : ℝ),rfl⟩,hz⟩
  refine ⟨approximate,hcircleClose,?_,?_,hfinite⟩
  · rw [hcarrier]
    exact isCompact_range γ.continuous
  · rw [hcarrier]
    exact hγH

/-- The SAME actual H contains the homotopy of the quotient-circle maps.
An interval homotopy that might lose the circle class is not substituted. -/
theorem exists_finite_seam_loop_approximation {P : Cell} (T : Refinement P)
    (H : Set BoundarySpace) (hH : IsOpen H) (initial : ClosedLoop H) :
    ∃ approximate : ClosedLoop H,
      (toCircle initial).Homotopic (toCircle approximate) ∧
      IsCompact (loopCarrier approximate) ∧ loopCarrier approximate ⊆ H ∧
      (loopCarrier approximate ∩ T.seams).Finite := by
  obtain ⟨ε,hε,hhom⟩ := exists_uniform_homotopy_radius H hH (toCircle initial)
  obtain ⟨approximate,hclose,hK,hKH,hfinite⟩ :=
    exists_uniform_finite_seam_loop_approximation T H hH initial ε hε
  have hinitial : (⟨fun z => (toCircle initial z).val,
      continuous_subtype_val.comp (toCircle initial).continuous⟩ : C(loopCircle,BoundarySpace)) =
      toCircle (ambientLoop initial) := by
    apply ContinuousMap.ext
    intro z
    exact (ambient_toCircle_apply initial z).symm
  obtain ⟨hg,hh⟩ := hhom (toCircle (ambientLoop approximate)) (by
    rw [hinitial]
    exact hclose)
  have hsame : (⟨fun z => ⟨toCircle (ambientLoop approximate) z,hg z⟩,
      (toCircle (ambientLoop approximate)).continuous.subtype_mk _⟩ : C(loopCircle,H)) =
      toCircle approximate := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    exact ambient_toCircle_apply approximate z
  rw [hsame] at hh
  exact ⟨approximate,hh,hK,hKH,hfinite⟩

end RauzyN4.R148FiniteSeamLoopApproximation
