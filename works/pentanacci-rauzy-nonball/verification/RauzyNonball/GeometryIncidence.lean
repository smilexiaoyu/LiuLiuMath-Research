import RauzyNonball.GeometryGridWalk
import RauzyNonball.TopologyIncidence
import Mathlib.Topology.LocallyFinite

/-! Passing from integer strip walks at vanishing mesh to incidence at a point. -/

open scoped Topology

namespace RauzyNonball.Geometry
open Set Metric Filter Relation

variable {p : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- A neighborhood of a point meets only the closed members that contain the point. -/
theorem incident_clearance {ι : Type*} {T : ι → Set E} (hf : LocallyFinite T)
    (hc : ∀ i, IsClosed (T i)) (y : E) :
    ∃ ε > 0, ∀ i x, x ∈ T i → dist x y < ε → y ∈ T i := by
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp (hf.iInter_compl_mem_nhds hc y)
  refine ⟨ε,hε,fun i x hi hx => ?_⟩
  by_contra hy
  exact (mem_iInter₂.mp (hb (mem_ball.mpr hx)) i hy) hi

/-- Closed parent tiles and anchors of inverse paths give connected full incidence
when the operators flatten the unit grid. The only transitions used are concrete
parent iterates of integer strip walks. -/
theorem incidenceWalk_of_shrinking_strips {r : ℝ} (hr : 1/2 < r)
    (hroot : partialWeight r (p+1) = 1)
    (T : (Fin (p+1) → ℤ) → Set E) (hf : LocallyFinite T) (hc : ∀ i, IsClosed (T i))
    (L : ℕ → (Fin (p+1) → ℝ) →L[ℝ] E) (hL : Tendsto (fun m => ‖L m‖) atTop (𝓝 0))
    (anchor : ∀ m w, InStrip r w → L m (castCorner w) ∈ T ((parent r)^[m] w))
    (addresses : ∀ y i, y ∈ T i → ∃ w : ℕ → Fin (p+1) → ℤ,
      (∀ m, InStrip r (w m) ∧ (parent r)^[m] (w m) = i) ∧
      Tendsto (fun m => L m (castCorner (w m))) atTop (𝓝 y))
    (y : E) {i j : Fin (p+1) → ℤ} (hi : y ∈ T i) (hj : y ∈ T j) :
    Topology.IncidenceWalk T (fun u v => nu (u-v) ≤ 1) y i j := by
  obtain ⟨ε,hε,clear⟩ := incident_clearance hf hc y
  obtain ⟨w,hw,hwy⟩ := addresses y i hi
  obtain ⟨v,hv,hvy⟩ := addresses y j hj
  have hε2 : 0 < ε/2 := half_pos hε
  have hsmall : ∀ᶠ m in atTop, ‖L m‖*((p:ℝ)+1) < ε/2 := by
    have h := hL.mul_const ((p:ℝ)+1)
    exact h.eventually_lt_const (by simpa using hε2)
  have hwNear := hwy.eventually (Metric.ball_mem_nhds y hε2)
  have hvNear := hvy.eventually (Metric.ball_mem_nhds y hε2)
  obtain ⟨m,hm,hmw,hmv⟩ := (hsmall.and (hwNear.and hvNear)).exists
  let A (u : Fin (p+1) → ℤ) := InStrip r u ∧ y ∈ T ((parent r)^[m] u)
  have hA (u : Fin (p+1) → ℤ) (hus : InStrip r u)
      (hh : ∃ x ∈ segment ℝ (castCorner (w m)) (castCorner (v m)),
        ‖castCorner u-x‖ ≤ (p:ℝ)+1) : A u := by
    obtain ⟨x,⟨a,b,ha,hb,hab,he⟩,hxu⟩ := hh
    have hxy : L m x ∈ ball y (ε/2) := by
      rw [← he,map_add,map_smul,map_smul]
      exact (convex_ball y _) hmw hmv ha hb hab
    have hdist : dist (L m (castCorner u)) (L m x) < ε/2 := calc
      _ = ‖L m (castCorner u-x)‖ := by rw [dist_eq_norm,map_sub]
      _ ≤ ‖L m‖*‖castCorner u-x‖ := (L m).le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_left hxu (norm_nonneg _)
      _ < ε/2 := hm
    refine ⟨hus,clear _ _ (anchor m _ hus) ?_⟩
    have htri := dist_triangle (L m (castCorner u)) (L m x) y
    have := mem_ball.mp hxy
    linarith
  have walk := strip_segment_walk (by linarith : 0 < r) hroot (hw m).1 (hv m).1 A hA
  have prodWalk : Topology.IncidenceWalk T (fun u v => nu (u-v) ≤ 1) y
      ((parent r)^[m] (w m)) ((parent r)^[m] (v m)) :=
    ReflTransGen.lift ((parent r)^[m]) (fun a b h =>
      ⟨h.1.2,h.2.1.2,(nu_ancestor_le hr hroot h.1.1 h.2.1.1 m).trans h.2.2⟩) _ _ walk
  simpa only [(hw m).2,(hv m).2] using prodWalk

#print axioms incidenceWalk_of_shrinking_strips
end RauzyNonball.Geometry
