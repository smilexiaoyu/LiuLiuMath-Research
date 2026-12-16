import RauzyN4.R148ActualStoppingCellControlledFilling
import RauzyN4.R148ActualCofinalStoppingCores
import RauzyN4.ControlledCircleFilling
import DifferentialGeometry.Topology.Homotopy.FreeLoopNullhomotopy
import Mathlib.Topology.Subpath

/-!
Uniform small endpoint-fixed homotopies in a complete actual stopping cell.

The only filling input is the existing actual-cell EX circle extension. Its
entire disk is lifted into the same cell intersected with the target ball
before any based nullhomotopy or path cancellation is performed. Compactness
of the complete cell makes the input radius uniform over all centers and all
later paths. The resulting local strip retains every closed-interval time.

This does not assert a filling in the cell interior, an open-side zero group,
or the complete E1 closed-cover path segmentation theorem.
-/

noncomputable section
open Set Topology
open scoped unitInterval

namespace RauzyN4.R148ActualStoppingCellSmallPathHomotopy

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

/-! These two private conversions reuse the fixed disk/free-loop and actual
path quotient APIs. They make no simple-connectivity assumption. -/
private theorem based_null_of_disk
    {X : Type*} [TopologicalSpace X] {x : X}
    (p : Path x x) (F : C(PathDisk.Disk, X))
    (hF : F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) =
      PathDisk.boundaryLoop p) :
    p.Homotopic (Path.refl x) := by
  have hB : (PathDisk.boundaryLoop p).Nullhomotopic :=
    DifferentialGeometry.Topology.nullhomotopic_of_exists_continuous_closedBall
      (E := ℂ) (c := 0) (r := 1) (by norm_num) ⟨F, hF⟩
  have hC := hB.comp_left
    (PathDisk.circleParameter.symm :
      C(DifferentialGeometry.Topology.loopCircle, PathDisk.Sphere))
  have he : (PathDisk.boundaryLoop p).comp
      (PathDisk.circleParameter.symm :
        C(DifferentialGeometry.Topology.loopCircle, PathDisk.Sphere)) =
      DifferentialGeometry.Topology.pathToCircle p := by
    apply ContinuousMap.ext
    intro z
    change DifferentialGeometry.Topology.pathToCircle p
      (PathDisk.circleParameter (PathDisk.circleParameter.symm z)) =
        DifferentialGeometry.Topology.pathToCircle p z
    rw [PathDisk.circleParameter.apply_symm_apply]
  rw [he] at hC
  exact (DifferentialGeometry.Topology.pathToCircle_nullhomotopic_iff p).mp hC

private theorem homotopic_of_difference_null
    {X : Type*} [TopologicalSpace X] {a b : X}
    (p q : Path a b)
    (h : (p.trans q.symm).Homotopic (Path.refl a)) : p.Homotopic q := by
  have he := congrArg
    (fun z : Path.Homotopic.Quotient a a =>
      z.trans (Path.Homotopic.Quotient.mk q))
    (Path.Homotopic.Quotient.eq.mpr h)
  apply Path.Homotopic.Quotient.eq.mp
  simpa only [Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans] using he

private theorem actual_pointwise_small_path_homotopy
    (blocks : OriginalStopping.Blocks) (c : stablePlane)
    (hc : c ∈ OriginalStopping.planeCell blocks) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ ε ∧ ∀ a b : stablePlane, ∀ p q : Path a b,
      (∀ t, p t ∈ OriginalStopping.planeCell blocks ∩ Metric.ball c δ) →
      (∀ t, q t ∈ OriginalStopping.planeCell blocks ∩ Metric.ball c δ) →
      ∃ H : p.Homotopy q,
        ∀ z : I × I, H z ∈ OriginalStopping.planeCell blocks ∩ Metric.ball c ε := by
  classical
  obtain ⟨δ, hδ, hδε, hfill⟩ :=
    RauzyN4.R148ActualStoppingCellControlledFilling.originalStopping_planeCell_controlled_circle_filling
      blocks c hc ε hε
  refine ⟨δ, hδ, hδε, ?_⟩
  intro a b p q hp hq
  let K : Set stablePlane := OriginalStopping.planeCell blocks
  let Y : Set stablePlane := K ∩ Metric.ball c ε
  have hpY (t : I) : p t ∈ Y :=
    ⟨(hp t).1, Metric.mem_ball.mpr
      (lt_of_lt_of_le (Metric.mem_ball.mp (hp t).2) hδε)⟩
  have hqY (t : I) : q t ∈ Y :=
    ⟨(hq t).1, Metric.mem_ball.mpr
      (lt_of_lt_of_le (Metric.mem_ball.mp (hq t).2) hδε)⟩
  have ha : a ∈ Y := by
    have h := hpY 0
    rwa [p.source] at h
  have hb : b ∈ Y := by
    have h := hpY 1
    rwa [p.target] at h
  let P : Path (⟨a, ha⟩ : Y) ⟨b, hb⟩ :=
    { toFun := fun t => ⟨p t, hpY t⟩
      continuous_toFun := p.continuous.subtype_mk _
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  let Q : Path (⟨a, ha⟩ : Y) ⟨b, hb⟩ :=
    { toFun := fun t => ⟨q t, hqY t⟩
      continuous_toFun := q.continuous.subtype_mk _
      source' := Subtype.ext q.source
      target' := Subtype.ext q.target }
  let R : Path (⟨a, ha⟩ : Y) ⟨a, ha⟩ := P.trans Q.symm
  have hR (t : I) : (R t : stablePlane) ∈ K ∩ Metric.ball c δ := by
    have ht : (P.trans Q.symm) t ∈ range P ∪ range Q := by
      rw [← Path.symm_range Q, ← Path.trans_range P Q.symm]
      exact ⟨t, rfl⟩
    change ((P.trans Q.symm) t : stablePlane) ∈ K ∩ Metric.ball c δ
    rcases ht with ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [← hs]
      exact hp s
    · rw [← hs]
      exact hq s
  let inclusion : C(Y, stablePlane) := ⟨Subtype.val, continuous_subtype_val⟩
  let f : C(PathDisk.Sphere, stablePlane) :=
    inclusion.comp (PathDisk.boundaryLoop R)
  have hf : range f ⊆ K ∩ Metric.ball c δ := by
    rintro y ⟨z, rfl⟩
    obtain ⟨t, rfl⟩ := ControlledCircle.boundaryPoint_surjective z
    change (PathDisk.boundaryLoop R (PathDisk.boundaryPoint t) : stablePlane) ∈
      K ∩ Metric.ball c δ
    rw [PathDisk.boundaryLoop_parameter]
    exact hR t
  obtain ⟨F, htrace, hF⟩ := hfill f hf
  let D : C(PathDisk.Disk, Y) :=
    ⟨fun z => ⟨F z, hF ⟨z, rfl⟩⟩, F.continuous.subtype_mk _⟩
  have htraceY : D.comp
      (ContinuousMap.inclusion Metric.sphere_subset_closedBall) =
      PathDisk.boundaryLoop R := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    change F (ContinuousMap.inclusion Metric.sphere_subset_closedBall z) =
      (PathDisk.boundaryLoop R z : stablePlane)
    exact congrArg (fun m : C(PathDisk.Sphere, stablePlane) => m z) htrace
  have hPQ : P.Homotopic Q :=
    homotopic_of_difference_null P Q (based_null_of_disk R D htraceY)
  let J : P.Homotopy Q := Classical.choice hPQ
  let H : p.Homotopy q :=
    { toFun := fun z => (J z : stablePlane)
      continuous_toFun := continuous_subtype_val.comp J.continuous
      map_zero_left := fun t => congrArg (fun x : Y => (x : stablePlane)) (J.apply_zero t)
      map_one_left := fun t => congrArg (fun x : Y => (x : stablePlane)) (J.apply_one t)
      prop' := fun u t ht => congrArg (fun x : Y => (x : stablePlane)) (J.prop' u t ht) }
  exact ⟨H, fun z => (J z).property⟩

/-- One positive radius is chosen before every center, every pair of endpoints,
and every two same-endpoint paths in the actual complete cell. The entire
endpoint-fixed homotopy remains in that cell and in the prescribed target ball. -/
theorem originalStopping_planeCell_uniform_small_path_homotopy
    (blocks : OriginalStopping.Blocks) :
    ∀ ε : ℝ, 0 < ε → ∃ δ > 0, δ ≤ ε ∧
      ∀ c ∈ OriginalStopping.planeCell blocks,
        ∀ a b : stablePlane, ∀ p q : Path a b,
          (∀ t, p t ∈ OriginalStopping.planeCell blocks ∩ Metric.ball c δ) →
          (∀ t, q t ∈ OriginalStopping.planeCell blocks ∩ Metric.ball c δ) →
          ∃ H : p.Homotopy q,
            ∀ z : I × I, H z ∈ OriginalStopping.planeCell blocks ∩ Metric.ball c ε := by
  classical
  intro ε hε
  let K : Set stablePlane := OriginalStopping.planeCell blocks
  have hlocal (k : ↥K) :
      ∃ d > 0, d ≤ ε / 2 ∧ ∀ a b : stablePlane, ∀ p q : Path a b,
        (∀ t, p t ∈ K ∩ Metric.ball k.val d) →
        (∀ t, q t ∈ K ∩ Metric.ball k.val d) →
        ∃ H : p.Homotopy q,
          ∀ z : I × I, H z ∈ K ∩ Metric.ball k.val (ε / 2) :=
    actual_pointwise_small_path_homotopy blocks k.val k.property (ε / 2) (half_pos hε)
  choose d hd hde hhom using hlocal
  have hcover : K ⊆ ⋃ k : ↥K, Metric.ball k.val (d k) := by
    intro c hc
    exact mem_iUnion.mpr ⟨⟨c, hc⟩, Metric.mem_ball_self (hd ⟨c, hc⟩)⟩
  obtain ⟨radius, hradius, hballs⟩ := lebesgue_number_lemma_of_metric
    (c := fun k : ↥K => Metric.ball k.val (d k))
    (RauzyN4.R148ActualCofinalStoppingCores.whole_planeCell_isCompact blocks)
    (fun _ => Metric.isOpen_ball) hcover
  let δ : ℝ := min radius ε
  have hδ : 0 < δ := lt_min hradius hε
  have hδradius : δ ≤ radius := min_le_left _ _
  refine ⟨δ, hδ, min_le_right _ _, ?_⟩
  intro c hc a b p q hp hq
  obtain ⟨k, hk⟩ := hballs c hc
  have hp' (t : I) : p t ∈ K ∩ Metric.ball k.val (d k) :=
    ⟨(hp t).1, hk (Metric.mem_ball.mpr
      (lt_of_lt_of_le (Metric.mem_ball.mp (hp t).2) hδradius))⟩
  have hq' (t : I) : q t ∈ K ∩ Metric.ball k.val (d k) :=
    ⟨(hq t).1, hk (Metric.mem_ball.mpr
      (lt_of_lt_of_le (Metric.mem_ball.mp (hq t).2) hδradius))⟩
  obtain ⟨H, hH⟩ := hhom k a b p q hp' hq'
  have hcNear : dist c k.val < d k :=
    Metric.mem_ball.mp (hk (Metric.mem_ball_self hradius))
  have hkNear : dist k.val c < ε / 2 := by
    rw [dist_comm]
    exact lt_of_lt_of_le hcNear (hde k)
  refine ⟨H, ?_⟩
  intro z
  refine ⟨(hH z).1, Metric.mem_ball.mpr ?_⟩
  have hzNear := Metric.mem_ball.mp (hH z).2
  have htri := dist_triangle (H z) k.val c
  linarith

/-! A continuous clamped inverse of the actual subpath parameter. No path
values are sampled or omitted, including the original closed endpoints. -/
private def intervalCoordinate (l r : I) : C(I, I) :=
  { toFun := fun t => Set.projIcc (0 : ℝ) 1 zero_le_one
      (((t : ℝ) - (l : ℝ)) / ((r : ℝ) - (l : ℝ)))
    continuous_toFun := by
      apply continuous_projIcc.comp
      fun_prop }

private theorem intervalCoordinate_value {l r : I} (hlt : l < r)
    {t : I} (ht : t ∈ Icc l r) :
    (intervalCoordinate l r t : ℝ) =
      ((t : ℝ) - (l : ℝ)) / ((r : ℝ) - (l : ℝ)) := by
  have hd : 0 < (r : ℝ) - (l : ℝ) := sub_pos.mpr hlt
  have ht0 : 0 ≤ (t : ℝ) - (l : ℝ) := sub_nonneg.mpr ht.1
  have ht1 : (t : ℝ) - (l : ℝ) ≤ (r : ℝ) - (l : ℝ) :=
    sub_le_sub_right (show (t : ℝ) ≤ (r : ℝ) from ht.2) (l : ℝ)
  have hm : ((t : ℝ) - (l : ℝ)) / ((r : ℝ) - (l : ℝ)) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht0 hd.le, (div_le_one hd).mpr ht1⟩
  change (Set.projIcc (0 : ℝ) 1 zero_le_one _ : ℝ) = _
  rw [Set.projIcc_of_mem zero_le_one hm]

private theorem intervalCoordinate_left {l r : I} (hlt : l < r) :
    intervalCoordinate l r l = 0 := by
  apply Subtype.ext
  rw [intervalCoordinate_value hlt ⟨le_rfl, hlt.le⟩]
  simp

private theorem intervalCoordinate_right {l r : I} (hlt : l < r) :
    intervalCoordinate l r r = 1 := by
  apply Subtype.ext
  rw [intervalCoordinate_value hlt ⟨hlt.le, le_rfl⟩]
  have hd : (r : ℝ) - (l : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
  simp [hd]

private theorem convexComb_intervalCoordinate {l r : I} (hlt : l < r)
    {t : I} (ht : t ∈ Icc l r) :
    Set.Icc.convexComb l r (intervalCoordinate l r t) = t := by
  apply Subtype.ext
  rw [Set.Icc.coe_convexComb, intervalCoordinate_value hlt ht]
  have hd : (r : ℝ) - (l : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
  field_simp [hd]
  ring

private theorem intervalCoordinate_convexComb {l r : I} (hlt : l < r) (v : I) :
    intervalCoordinate l r (Set.Icc.convexComb l r v) = v := by
  have hm : Set.Icc.convexComb l r v ∈ Icc l r := by
    rw [← Set.uIcc_of_le hlt.le, ← Path.range_subpathAux l r]
    exact ⟨v, rfl⟩
  apply Subtype.ext
  rw [intervalCoordinate_value hlt hm, Set.Icc.coe_convexComb]
  have hd : (r : ℝ) - (l : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
  field_simp [hd]
  ring

/-- The same uniform radius supplies FA's literal parameter strip. Both
vertical edges, the entire closed bottom interval, and the complete replacement
path on the top edge are exact; the whole square stays in the target ball. -/
theorem originalStopping_planeCell_uniform_small_subpath_strip
    (blocks : OriginalStopping.Blocks) :
    ∀ ε : ℝ, 0 < ε → ∃ δ > 0, δ ≤ ε ∧
      ∀ c ∈ OriginalStopping.planeCell blocks,
        ∀ a b : stablePlane, ∀ γ : Path a b, ∀ l r : I, l < r →
          ∀ q : Path (γ l) (γ r),
            (∀ t ∈ Icc l r, γ t ∈ OriginalStopping.planeCell blocks ∩ Metric.ball c δ) →
            (∀ v, q v ∈ OriginalStopping.planeCell blocks ∩ Metric.ball c δ) →
            ∃ S : C(I × I, stablePlane),
              (∀ u, S (l, u) = γ l) ∧
              (∀ u, S (r, u) = γ r) ∧
              (∀ t ∈ Icc l r, S (t, 0) = γ t) ∧
              (∀ v, S (Set.Icc.convexComb l r v, 1) = q v) ∧
              ∀ z : I × I, S z ∈ OriginalStopping.planeCell blocks ∩ Metric.ball c ε := by
  intro ε hε
  obtain ⟨δ, hδ, hδε, hhom⟩ :=
    originalStopping_planeCell_uniform_small_path_homotopy blocks ε hε
  refine ⟨δ, hδ, hδε, ?_⟩
  intro c hc a b γ l r hlt q hγ hq
  have hγ' (v : I) :
      γ.subpath l r v ∈ OriginalStopping.planeCell blocks ∩ Metric.ball c δ := by
    have hm : γ.subpath l r v ∈ γ '' Icc l r := by
      rw [← Path.range_subpath_of_le γ l r hlt.le]
      exact ⟨v, rfl⟩
    obtain ⟨t, ht, he⟩ := hm
    rw [← he]
    exact hγ t ht
  obtain ⟨H, hH⟩ := hhom c hc (γ l) (γ r) (γ.subpath l r) q hγ' hq
  let S : C(I × I, stablePlane) :=
    ⟨fun z => H (z.2, intervalCoordinate l r z.1),
      H.continuous.comp (continuous_snd.prodMk
        ((intervalCoordinate l r).continuous.comp continuous_fst))⟩
  refine ⟨S, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    change H (u, intervalCoordinate l r l) = γ l
    rw [intervalCoordinate_left hlt]
    exact H.source u
  · intro u
    change H (u, intervalCoordinate l r r) = γ r
    rw [intervalCoordinate_right hlt]
    exact H.target u
  · intro t ht
    change H (0, intervalCoordinate l r t) = γ t
    exact (H.apply_zero _).trans (congrArg γ (convexComb_intervalCoordinate hlt ht))
  · intro v
    change H (1, intervalCoordinate l r (Set.Icc.convexComb l r v)) = q v
    rw [intervalCoordinate_convexComb hlt v]
    exact H.apply_one v
  · intro z
    exact hH (z.2, intervalCoordinate l r z.1)

end RauzyN4.R148ActualStoppingCellSmallPathHomotopy
