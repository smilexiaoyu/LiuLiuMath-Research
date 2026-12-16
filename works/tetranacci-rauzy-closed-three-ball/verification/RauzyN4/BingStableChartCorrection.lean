import RauzyN4.BingPairedStageLimit

noncomputable section
open Set Metric Topology Filter
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingStableChartCorrection
open BingOriginalSphereRetraction BingActualPairedStage R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 900000

def BiClose (r : ℝ) (F G : E ≃ₜ E) : Prop :=
  (∀ x : E, dist (F x) (G x) < r) ∧ (∀ y : E, dist (F.symm y) (G.symm y) < r)

/-- Any supported homeomorphism carries the supporting set into itself. -/
theorem stays {O : Set E} (H : E ≃ₜ E) (h : EqOn H id Oᶜ) : MapsTo H O O := by
  intro x hx
  by_contra hn
  have he : H (H x) = H x := h hn
  exact hn ((H.injective he).symm ▸ hx)

/-- Uniform continuity on the whole ambient space follows by subtracting the identity. -/
theorem uniform_of_fixed_off_compact {K : Set E} (hK : IsCompact K) (H : E ≃ₜ E)
    (h : EqOn H id Kᶜ) : UniformContinuous H := by
  have hz : (fun x => H x - x) =ᶠ[cocompact E] (fun _ => (0 : E)) := by
    filter_upwards [hK.compl_mem_cocompact] with x hx
    exact sub_eq_zero.mpr (h hx)
  have hd := (H.continuous.sub continuous_id).uniformContinuous_of_tendsto_cocompact
    (tendsto_const_nhds.congr' hz.symm)
  simpa only [Pi.add_def, Pi.sub_apply, sub_add_cancel, id_eq] using hd.add (uniformContinuous_id (α := E))

/-- A chart assembled from these two coordinate changes carries the actual
incoming ball, retains its anchor and open precision, and uses its actual inverse. -/
def transferredStage {C W : Set E} (s : Stage C W) (H J : E ≃ₜ E)
    (hH : IsPLHomeomorphOn H univ univ) (hfix : EqOn H id ((euclideanInside ∩ W) \ C)ᶜ)
    (hJ : EqOn J id (closedBall (0:E) 1)) : Stage C W := by
  let F := J.symm.trans (s.chart.trans H)
  have hball : EqOn F (s.chart.trans H) (closedBall (0:E) 1) := by
    intro x hx
    change H (s.chart (J.symm x)) = H (s.chart x)
    rw [show J.symm x = x from J.symm_apply_eq.mpr (hJ hx).symm]
  refine ⟨H '' s.carrier, s.pl.of_isPLHomeomorphOn (hH.restrict s.pl.isPolyhedron (subset_univ _)),
    ?_, ?_, ?_, F, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    apply stays H _ (s.inside hx)
    exact hfix.mono (compl_subset_compl.mpr (fun _ hx => hx.1.1))
  · intro x hx
    rw [← H.image_interior]
    exact ⟨x,s.core hx,hfix (fun h => h.2 hx)⟩
  · rw [← H.image_frontier]
    rintro _ ⟨x,hx,rfl⟩
    exact stays H (hfix.mono (compl_subset_compl.mpr (fun _ hz => hz.1.2))) (s.precision hx)
  · rw [(hball.mono sphere_subset_closedBall).image_eq]
    change (H ∘ s.chart) '' _ = _
    rw [Set.image_comp,s.boundary,H.image_frontier]

/-- The reference chart can be a topological limit with no PL structure on its
sphere. Every point of that sphere must still lie in the open working side. -/
theorem reference_pair {C W V : Set E} (hC : IsCompact C) (hW : IsOpen W) (hV : IsOpen V)
    (heV : range e ⊆ V) (G : E ≃ₜ E)
    (hP : G '' sphere (0:E) 1 ⊆ (euclideanInside ∩ W) \ C)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ (H J : E ≃ₜ E) (b c : ℝ), 0 < b ∧ 0 < c ∧
      IsPLHomeomorphOn H univ univ ∧ IsPLHomeomorphOn J univ univ ∧
      EqOn H id ((euclideanInside ∩ W) \ C)ᶜ ∧
      EqOn J id (((G.trans H) ⁻¹' V) \ closedBall (0:E) 1)ᶜ ∧
      let F := J.symm.trans (G.trans H)
      (∀ x : E, dist (F x) (G x) < α) ∧ (∀ y : E, dist (F.symm y) (G.symm y) < β) ∧
      (∀ p : S2, dist (F p.val) (e p) + b ≤ dist (G p.val) (e p)) ∧
      (∀ p : S2, dist (F.symm (e p)) p.val + c ≤ dist (G.symm (e p)) p.val) := by
  let P := G '' sphere (0:E) 1
  let O := (euclideanInside ∩ W) \ C
  have hpc : IsCompact P := (isCompact_sphere (0:E) 1).image G.continuous
  have hO : IsOpen O := (euclideanInside_isOpen.inter hW).sdiff hC.isClosed
  let g : S2 ≃ₜ P := G.image _
  let f : C(P,E) := e.comp (g.symm : C(P,S2))
  obtain ⟨γ,hγ,hbuf⟩ := hpc.exists_cthickening_subset_open euclideanInside_isOpen
    (hP.trans (fun _ hz => hz.1.1))
  have hgap (x : P) : γ ≤ dist x.val (f x) := by
    by_contra! hlt
    have hi := hbuf (mem_cthickening_of_dist_le (f x) x.val γ P x.property ((dist_comm _ _).trans_le hlt.le))
    exact actualComplementPair.left_subset_compl hi (boundaryEmbedding_range.subset (mem_range_self (g.symm x)))
  obtain ⟨H,b,hb,hH,hfix,hf,hi,hgain⟩ := BingCompactPLAdvance.advance_towards hpc hO hP f hγ hgap G
    (half_pos hα) (half_pos hβ)
  let L := G.trans H
  have hL : L '' sphere (0:E) 1 ⊆ euclideanInside := by
    rintro _ ⟨x,hx,rfl⟩
    exact stays H (hfix.mono (compl_subset_compl.mpr (fun _ hz => hz.1.1)))
      (hP (mem_image_of_mem G hx)).1.1
  have hinV : L.symm '' range e ⊆ L ⁻¹' V := by
    rintro _ ⟨x,hx,rfl⟩
    change L (L.symm x) ∈ V
    simpa using heV hx
  obtain ⟨J,c,hc,hJ,hJfix,hclosed,hforward,hinverse,hg⟩ := BingCompactPLAdvance.inverse_compact_step L hL
    (hV.preimage L.continuous) hinV (half_pos hα) (half_pos hβ)
  let F := J.symm.trans L
  refine ⟨H,J,b,c,hb,hc,hH,hJ,hfix,hJfix,?_,?_,?_,?_⟩
  · intro x
    have h₁ : dist (F x) (L x) < α/2 := hforward x
    have h₂ : dist (L x) (G x) < α/2 := hf (G x)
    exact (dist_triangle (F x) (L x) (G x)).trans_lt (by linarith)
  · intro y
    exact (dist_triangle (F.symm y) (L.symm y) (G.symm y)).trans_lt (by linarith [hinverse y,hi y])
  · intro p
    change dist (F p.val) (e p) + b ≤ _
    rw [hclosed (sphere_subset_closedBall p.property)]
    have hg' : f (g p) = e p := congrArg e (g.symm_apply_apply p)
    have hb' := hgain (g p)
    rw [hg'] at hb'
    exact hb'
  · intro p
    have he : H (e p) = e p := hfix (fun h => actualComplementPair.left_subset_compl h.1.1
      (boundaryEmbedding_range.subset (mem_range_self p)))
    have hl : L.symm (e p) = G.symm (e p) := congrArg G.symm (H.symm_apply_eq.mpr he.symm)
    exact hl ▸ hg p

end RauzyN4.BingStableChartCorrection
