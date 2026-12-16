import RauzyN4.BingTerminalHistory
import DifferentialGeometry.Topology.Connected.SeparatorLocation

/-! The inside terminal history meets every exterior chart ray from an earlier
terminal. One finite chart radius bounds every later terminal. -/

noncomputable section

open Set Metric Topology
open DifferentialGeometry.Topology
open scoped ContinuousMap

namespace RauzyN4.BingOrderedRayCrossing

open BingTerminalHistory BingTerminalCollarSelection
open BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000

local notation "A" => sphere (0 : E) 1

private theorem fixedWordBoundary_eq_euclideanBoundary :
    fixedWordBoundary = euclideanBoundary :=
  fixedWordBoundary_eq_embedding_range.trans boundaryEmbedding_range

private theorem inside_terminal {a : E} (ha : a ∈ euclideanInside)
    {C : C(unitInterval × S2, E)} {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, Transition a C b n (F n) (F (n+1))) (n : ℕ) :
    (s n).chosen.stage.terminal ⊆ euclideanInside := by
  intro x hx
  have h := ((s n).chosen.stage.terminal_subset hx).1
  rw [boundaryEmbedding_range, connectedComponentIn_eq_inside ha] at h
  exact h

private theorem outsideClosure_avoids {T : Set E} (hT : T ⊆ euclideanInside) :
    closure euclideanOutside ⊆ Tᶜ := by
  rw [closureOutside]
  exact compl_subset_compl.mpr hT

private theorem norm_radial {r : ℝ} (hr : 0 ≤ r) (q : S2) :
    ‖r • (q : E)‖ = r := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr,
    mem_sphere_zero_iff_norm.mp q.property, mul_one]

/-- For any chart of an earlier terminal, a single finite interval contains
a contact with every later terminal on each exterior ray. Every point of
each later terminal also has chart norm strictly between the two endpoints. -/
theorem exists_uniform_ordered_ray_coverage {a : E} (ha : a ∈ euclideanInside)
    {C : C(unitInterval × S2, E)} {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, Transition a C b n (F n) (F (n+1))) (k : ℕ) (G : E ≃ₜ E)
    (hG : G '' A = (s k).chosen.stage.terminal) :
    ∃ R : ℝ, 1 < R ∧ ∀ m, k < m →
      (∀ q : S2, ∃ r ∈ Ioo (1 : ℝ) R, G (r • (q : E)) ∈ (s m).chosen.stage.terminal) ∧
      (∀ x ∈ (s m).chosen.stage.terminal, ‖G.symm x‖ ∈ Ioo (1 : ℝ) R) := by
  let T (n : ℕ) := (s n).chosen.stage.terminal
  have hK : IsCompact (G.symm '' euclideanTile) :=
    euclideanTile_isCompact.image G.symm.continuous
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_ball_lt 1 (0 : E)
  have hR₀ : 0 ≤ R := by linarith
  have hRt (q : S2) : G (R • (q : E)) ∈ euclideanOutside := by
    rw [euclideanOutside_eq_compl]
    intro ht
    have hmem := hKR (mem_image_of_mem G.symm ht)
    have hlt : ‖R • (q : E)‖ < R := by
      simpa only [mem_ball, dist_zero_right, G.symm_apply_apply] using hmem
    rw [norm_radial hR₀ q] at hlt
    exact (lt_irrefl R) hlt
  let q₀ : S2 := BingOriginalDenseMarks.sphereParameter 0
  let y := boundaryEmbedding q₀
  have hy : y ∈ range boundaryEmbedding := mem_range_self _
  have hyB : y ∈ fixedWordBoundary := fixedWordBoundary_eq_embedding_range.symm ▸ hy
  have hyU : y ∈ closure euclideanOutside :=
    boundary_subset_closureOutside (boundaryEmbedding_range ▸ hy)
  have hU : IsPreconnected (closure euclideanOutside) :=
    euclideanOutside_isConnected.closure.isPreconnected
  have hord := (ordered_history s).2
  refine ⟨R, hR, ?_⟩
  intro m hkm
  have hinside : T m ⊆ euclideanInside := inside_terminal ha s m
  have havoid : closure euclideanOutside ⊆ (T m)ᶜ := outsideClosure_avoids hinside
  have hprot : T k ⊆ (s m).chosen.stage.protection :=
    (hord k m hkm).1.trans
      (subset_union_left.trans (s m).chosen.stage.protection_contains)
  have hsep : Separates (T m) (range boundaryEmbedding) (s m).chosen.stage.protection :=
    (s m).chosen.stage.separates_protection
  constructor
  · intro q
    let f (r : ℝ) := G (r • (q : E))
    have hf : Continuous f := G.continuous.comp (continuous_id.smul continuous_const)
    have hstart : f 1 ∈ (s m).chosen.stage.protection := by
      apply hprot
      change f 1 ∈ (s k).chosen.stage.terminal
      rw [← hG]
      simpa only [f, one_smul] using mem_image_of_mem G q.property
    have hfinish : f R ∈ closure euclideanOutside := subset_closure (hRt q)
    let L := f '' Icc (1 : ℝ) R
    have hL : IsPreconnected L := isPreconnected_Icc.image f hf.continuousOn
    have hLstart : f 1 ∈ L := mem_image_of_mem _ ⟨le_rfl, hR.le⟩
    have hLfinish : f R ∈ L := mem_image_of_mem _ ⟨hR.le, le_rfl⟩
    have hLU : IsPreconnected (L ∪ closure euclideanOutside) :=
      hL.union (f R) hLfinish hfinish hU
    obtain ⟨z, hzT, hzLU⟩ := hsep.inter_nonempty_of_isPreconnected hLU
      ⟨y, hy, Or.inr hyU⟩ ⟨f 1, hstart, Or.inl hLstart⟩
    have hzL : z ∈ L := hzLU.resolve_right fun hzU => havoid hzU hzT
    obtain ⟨r, hr, rfl⟩ := hzL
    have hr₁ : 1 < r := lt_of_le_of_ne hr.1 fun h =>
      hsep.right_subset_compl hstart (h.symm ▸ hzT)
    have hrR : r < R := lt_of_le_of_ne hr.2 fun h =>
      havoid hfinish (h ▸ hzT)
    exact ⟨r, ⟨hr₁, hrR⟩, hzT⟩
  · intro x hx
    have hxtile : x ∈ euclideanTile := by
      rw [← closureInside]
      exact subset_closure (hinside hx)
    have hupper : ‖G.symm x‖ < R := by
      simpa only [mem_ball, dist_zero_right] using hKR (mem_image_of_mem G.symm hxtile)
    let U := connectedComponentIn (T k)ᶜ y
    have hxU : x ∈ U := (hord k m hkm).2.1 y hyB hx
    have hzU : G (R • (q₀ : E)) ∈ U :=
      hU.subset_connectedComponentIn hyU (outsideClosure_avoids (inside_terminal ha s k))
        (subset_closure (hRt q₀))
    let d (z : E) : ℝ := ‖G.symm z‖
    have hd : Continuous d := G.symm.continuous.norm
    have hdR : d (G (R • (q₀ : E))) = R := by
      simpa only [d, G.symm_apply_apply] using norm_radial hR₀ q₀
    refine ⟨?_, hupper⟩
    by_contra! hle
    have hmem : (1 : ℝ) ∈ d '' U :=
      isPreconnected_connectedComponentIn.intermediate_value hxU hzU hd.continuousOn
        ⟨hle, hdR.symm ▸ hR.le⟩
    obtain ⟨z, hzU', hz⟩ := hmem
    have hzTk : z ∈ T k := by
      change z ∈ (s k).chosen.stage.terminal
      rw [← hG]
      exact ⟨G.symm z, mem_sphere_zero_iff_norm.mpr hz, G.apply_symm_apply z⟩
    exact (connectedComponentIn_subset _ _ hzU') hzTk

/-- All the later terminal spheres meet every exterior ray in an earlier
ambient chart, with a common finite outer radius for the entire tail. -/
theorem exists_uniform_ordered_ray_crossings {a : E} (ha : a ∈ euclideanInside)
    {C : C(unitInterval × S2, E)} {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, Transition a C b n (F n) (F (n+1))) (k : ℕ) (G : E ≃ₜ E)
    (hG : G '' A = (s k).chosen.stage.terminal) :
    ∃ R : ℝ, 1 < R ∧ ∀ m, k < m → ∀ q : S2,
      ∃ r ∈ Ioo (1 : ℝ) R, G (r • (q : E)) ∈ (s m).chosen.stage.terminal := by
  obtain ⟨R, hR, htail⟩ := exists_uniform_ordered_ray_coverage ha s k G hG
  exact ⟨R, hR, fun m hm => (htail m hm).1⟩

/-- For any positive stage budgets there is one actual history in the bounded
side. Its ray coverage holds for every earlier stage and any chart of it. -/
theorem exists_inside_history_with_ordered_ray_coverage
    (b : ℕ → ℝ) (hb : ∀ n, 0 < b n) :
    ∃ (a : E) (C : C(unitInterval × S2, E)) (F : ℕ → Frame a)
      (s : ∀ n, Transition a C b n (F n) (F (n+1))),
      a ∈ euclideanInside ∧
      (∀ q, C (1,q) = boundaryEmbedding q) ∧
      (∀ t q, t < 1 → C (t,q) ∈ euclideanInside) ∧
      ∀ k (G : E ≃ₜ E), G '' A = (s k).chosen.stage.terminal →
        ∃ R : ℝ, 1 < R ∧ ∀ m, k < m →
          (∀ q : S2, ∃ r ∈ Ioo (1 : ℝ) R,
            G (r • (q : E)) ∈ (s m).chosen.stage.terminal) ∧
          (∀ x ∈ (s m).chosen.stage.terminal, ‖G.symm x‖ ∈ Ioo (1 : ℝ) R) := by
  obtain ⟨a, ha⟩ := euclideanInside_isConnected.nonempty
  have haB : a ∈ fixedWordBoundaryᶜ := by
    rw [fixedWordBoundary_eq_euclideanBoundary, ← euclideanInside_union_outside]
    exact Or.inl ha
  obtain ⟨C, F, hEnd, hSide, ⟨s⟩⟩ := exists_terminal_history a haB b hb
  refine ⟨a, C, F, s, ha, hEnd, ?_, fun k G hG => exists_uniform_ordered_ray_coverage ha s k G hG⟩
  intro t q ht
  have h := hSide t q ht
  rwa [fixedWordBoundary_eq_euclideanBoundary, connectedComponentIn_eq_inside ha] at h

end RauzyN4.BingOrderedRayCrossing
