import RauzyN4.BingAnchorChartDegree

noncomputable section
open Set Metric Topology ContinuousMap
open DifferentialGeometry.LocalDegree
open scoped unitInterval

namespace RauzyN4.BingAnchorChartFloor
open BingOriginalSphereRetraction BingAnchorChartDegree BingActualPairedStage R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false

/-- Within the anchor-to-boundary distance, the straight tracks lie in the
punctured ambient space. The signed winding of such a stage must already match. -/
theorem winding_of_short_tracks {a : E} {W : Set E} (s : Stage {a} W)
    (ha : a ∈ euclideanInside)
    (h : ∀ p : S2, dist (s.chart p.val) (e p) < infDist a (range e)) :
    chartWinding s = winding (originalAt ha) := by
  let g : C(S2,E) := ⟨fun p => s.chart p.val,s.chart.continuous.comp continuous_subtype_val⟩
  let K := ContinuousMap.Homotopy.affine g e
  have avoid (z : I × S2) : K z ≠ a := by
    let b := infDist a (range e)
    have hi : g z.2 ∈ ball (e z.2) b := h z.2
    have hj : e z.2 ∈ ball (e z.2) b := mem_ball_self (BingOriginalSeparatingStage.anchor_gap ha).1
    have hm : K z ∈ ball (e z.2) b :=
      (convex_ball (e z.2) b).segment_subset hi hj (lineMap_mem_segment ℝ (g z.2) (e z.2) z.1.property)
    intro he
    rw [he] at hm
    exact (not_lt_of_ge (infDist_le_dist_of_mem (mem_range_self z.2))) (mem_ball.mp hm)
  let L : (chartBoundary s).Homotopy (originalAt ha) :=
    { toFun := fun z => ⟨K z, avoid z⟩
      continuous_toFun := K.continuous.subtype_mk _
      map_zero_left := fun p => Subtype.ext (K.apply_zero p)
      map_one_left := fun p => Subtype.ext (K.apply_one p) }
  exact euclideanSphereDegree_eq_of_homotopy ((ContinuousMap.Homotopy.refl (radialEquiv a).toFun).comp L)

/-- Every actual chain starting with the wrong orientation has one original
parameter with the same positive lower bound at every stage, even with unlimited budgets. -/
theorem one_parameter_floor {a : E} {W Ω : Set E} (seq : ℕ → Stage {a} W)
    (ha : a ∈ euclideanInside) {α β : ℕ → ℝ}
    (step : ∀ n, Advance Ω (seq n) (seq (n+1)) (α n) (β n))
    (hwrong : chartWinding (seq 0) ≠ winding (originalAt ha)) :
    ∃ p : S2, ∀ n, infDist a (range e) ≤ dist ((seq n).chart p.val) (e p) := by
  classical
  have invariant (n : ℕ) : chartWinding (seq n) = chartWinding (seq 0) := by
    induction n with
    | zero => rfl
    | succ n ih => exact (advance_preserves_winding (step n)).trans ih
  let K (n : ℕ) : Set S2 := {p | infDist a (range e) ≤ dist ((seq n).chart p.val) (e p)}
  have hclosed (n : ℕ) : IsClosed (K n) :=
    isClosed_le continuous_const (((seq n).chart.continuous.comp continuous_subtype_val).dist e.continuous)
  have hne (n : ℕ) : (K n).Nonempty := by
    by_contra emp
    apply hwrong
    refine (invariant n).symm.trans (winding_of_short_tracks (seq n) ha (fun p => lt_of_not_ge ?_))
    intro hp
    exact emp ⟨p,hp⟩
  have hdec (n : ℕ) : K (n+1) ⊆ K n := by
    obtain ⟨b,hb,hg⟩ := (step n).2.2.2.1
    intro p hp
    change infDist a (range e) ≤ dist ((seq (n+1)).chart p.val) (e p) at hp
    change infDist a (range e) ≤ dist ((seq n).chart p.val) (e p)
    linarith [hg p]
  obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K hdec hne
    (hclosed 0).isCompact hclosed
  exact ⟨p,mem_iInter.mp hp⟩

/-- On any selected actual carrier choose its two signs. The matched sign
admits real iterated updates, and switching sign obstructs every possible
cofinal paid chain from that seed irrespective of the size of its budgets. -/
theorem original_oriented_alternatives {a : E} (ha : a ∈ euclideanInside) {W Ω : Set E}
    (s : Stage {a} W) (hW : IsOpen W) (hΩ : IsOpen Ω) (heΩ : range e ⊆ Ω) :
    ∃ good bad : Stage {a} W, good.carrier = s.carrier ∧ bad.carrier = s.carrier ∧
      chartWinding good = winding (originalAt ha) ∧
      (∀ (α β : ℕ → ℝ), (∀ n, 0 < α n) → (∀ n, 0 < β n) →
        ∃ seq : ℕ → Stage {a} W, seq 0 = good ∧
          (∀ n, Advance Ω (seq n) (seq (n+1)) (α n) (β n)) ∧
          ∀ n, chartWinding (seq n) = winding (originalAt ha)) ∧
      0 < infDist a (range e) ∧
      (∀ (seq : ℕ → Stage {a} W) (α β : ℕ → ℝ), seq 0 = bad →
        (∀ n, Advance Ω (seq n) (seq (n+1)) (α n) (β n)) →
        ∃ p : S2, ∀ n, infDist a (range e) ≤ dist ((seq n).chart p.val) (e p)) := by
  obtain ⟨good,bad,hg,hb,hd,hn⟩ := oriented_seeds s
  refine ⟨good,bad,hg,hb,hd,?_,(BingOriginalSeparatingStage.anchor_gap ha).1,?_⟩
  · intro α β hα hβ
    obtain ⟨q,h0,hs⟩ := exists_paid_chain good isCompact_singleton hW hΩ heΩ α β hα hβ
    refine ⟨q,h0,hs,?_⟩
    intro n
    induction n with
    | zero => simpa only [h0] using hd
    | succ n ih => exact (advance_preserves_winding (hs n)).trans ih
  · intro q α β h0 hs
    apply one_parameter_floor q ha hs
    rw [h0,hn,hd]
    rcases Int.isUnit_iff.mp (original_winding_unit ha) with h | h <;> omega

end RauzyN4.BingAnchorChartFloor
