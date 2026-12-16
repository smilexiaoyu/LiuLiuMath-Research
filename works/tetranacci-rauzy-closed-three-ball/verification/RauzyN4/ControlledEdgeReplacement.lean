import RauzyN4.FrozenControlledEdgeGoal

noncomputable section
open Set Topology Classical Metric
open scoped ContinuousMap
namespace RauzyN4.ControlledEdgeReplacement
open DenseSideLocalPaths ControlledEdgeGoal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- Construct all actual replacement edges at once, preserving their shared
vertices and the entire marked boundary parameterization. -/
theorem controlled_edges {E : Type} [MetricSpace E]
    (U C : Set E) (hC : IsCompact C) (hdense : C ⊆ closure U)
    (hlocal : ∀ p ∈ C, LocalPathsAt U p) (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧
      ∀ (V J : Type) (v : V → E), (∀ x, v x ∈ C) →
      ∀ (s t : J → V) (P : ∀ e, Path (v (s e)) (v (t e))),
        (∀ e τ, dist (P e τ) (v (s e)) < η) →
        ∀ (B : Set V) (F : Set J),
          (∀ x ∈ B, v x ∈ U) →
          (∀ e ∈ F, s e ∈ B ∧ t e ∈ B) →
          (∀ e ∈ F, ∀ τ, P e τ ∈ U) →
          Nonempty (EdgeReplacement U v s t P B F ε) := by
  have heps : 0 < ε / 3 := by positivity
  obtain ⟨ρ, hρ, hm⟩ := compact_uniform U C hC hlocal (ε / 3) heps
  let η := min (ρ / 3) (ε / 3)
  have hη : 0 < η := lt_min (by positivity) heps
  have hηρ : η ≤ ρ / 3 := min_le_left _ _
  have hηε : η ≤ ε / 3 := min_le_right _ _
  refine ⟨η, hη, ?_⟩
  intro V J v hv s t P hsmall B F hB hFB hFP
  have hverts : ∀ x, ∃ y : U, dist (y : E) (v x) < η ∧
      (x ∈ B → (y : E) = v x) := by
    intro x
    by_cases hx : x ∈ B
    · exact ⟨⟨v x, hB x hx⟩, by simpa only [dist_self] using hη, fun _ => rfl⟩
    · obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp (hdense (hv x)) η hη
      exact ⟨⟨y, hy⟩, by simpa only [dist_comm] using hdist, fun hx' => (hx hx').elim⟩
  choose w hw hwB using hverts
  have hedges : ∀ e, ∃ q : Path (w (s e)) (w (t e)),
      (∀ τ, dist (q τ : E) (P e τ) < ε) ∧
      (e ∈ F → ∀ τ, (q τ : E) = P e τ) := by
    intro e
    by_cases he : e ∈ F
    · let q : Path (w (s e)) (w (t e)) :=
        { toFun := fun τ => ⟨P e τ, hFP e he τ⟩
          continuous_toFun := (P e).continuous.subtype_mk _
          source' := Subtype.ext ((P e).source.trans (hwB (s e) (hFB e he).1).symm)
          target' := Subtype.ext ((P e).target.trans (hwB (t e) (hFB e he).2).symm) }
      exact ⟨q, fun τ => by simpa only [q, Path.coe_mk_mk, dist_self] using hε, fun _ _ => rfl⟩
    · have hsρ : dist (w (s e) : E) (v (s e)) < ρ := by
        have hh := hw (s e); linarith
      have htρ : dist (w (t e) : E) (v (s e)) < ρ := by
        have hh := hw (t e)
        have hh' := hsmall e 1
        rw [Path.target] at hh'
        have ht := dist_triangle (w (t e) : E) (v (t e)) (v (s e))
        linarith
      obtain ⟨q, hq⟩ := hm (v (s e)) (hv (s e))
        (w (s e)) (w (s e)).property (w (t e)) (w (t e)).property hsρ htρ
      let qU : Path (w (s e)) (w (t e)) :=
        { toFun := fun τ => ⟨q τ, (hq τ).1⟩
          continuous_toFun := q.continuous.subtype_mk _
          source' := Subtype.ext q.source
          target' := Subtype.ext q.target }
      refine ⟨qU, ?_, fun h => (he h).elim⟩
      intro τ
      change dist (q τ) (P e τ) < ε
      have hh := (hq τ).2
      have hh' := hsmall e τ
      have ht := dist_triangle (q τ) (v (s e)) (P e τ)
      rw [dist_comm (v (s e)) (P e τ)] at ht
      linarith
  choose q hq hqF using hedges
  exact ⟨{ vertex := w
           vertex_close := fun x => lt_of_lt_of_le (hw x) (by linarith)
           vertex_fixed := hwB
           edge := q
           edge_close := hq
           edge_fixed := hqF }⟩

open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal

theorem original_controlled_edges : OriginalControlledEdgeGoal := by
  intro inside O hO C hC hCO ε hε
  obtain ⟨η, hη, h⟩ := controlled_edges (openSide inside ∩ O) C hC
    (hCO.trans (original_local_dense inside O hO))
    (fun p hp => original_localPaths_inter inside O hO p (hCO hp)) ε hε
  exact ⟨η, hη, fun V J _ _ v hv s t P hsmall B F hB hFB hFP =>
    h V J v hv s t P hsmall B F hB hFB hFP⟩

theorem original_frozen_goal : OriginalControlledEdgeGoal := original_controlled_edges

end RauzyN4.ControlledEdgeReplacement
