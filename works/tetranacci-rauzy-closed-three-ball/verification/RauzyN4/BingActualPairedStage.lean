import RauzyN4.BingCompactPLAdvance

noncomputable section
open Set Metric Topology Filter
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.BingActualPairedStage
open BingOriginalSphereRetraction R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false

/-- The actual PL ball, its prescribed compact core and boundary precision,
and the incoming ambient parametrization. -/
structure Stage (C W : Set E) where
  carrier : Set E
  pl : IsPLBall 3 carrier
  inside : carrier ⊆ euclideanInside
  core : C ⊆ interior carrier
  precision : frontier carrier ⊆ W
  chart : E ≃ₜ E
  boundary : chart '' sphere (0:E) 1 = frontier carrier

/-- Choose a chart for a true PL ball, with its actual frontier as the sphere image. -/
theorem chart_of_PL_ball {D : Set E} (hD : IsPLBall 3 D) :
    ∃ G : E ≃ₜ E, G '' sphere (0:E) 1 = frontier D := by
  obtain ⟨T,φ,hT,hn,_,hfr,_⟩ := hD.isPLSphere_frontier.isSimplyEmbedded.2 univ convex_univ
    isOpen_univ (subset_univ _)
  have heq := DifferentialGeometry.Analysis.IsCompact.eq_of_frontier_eq_convex_closed
    (hD.isPolyhedron.isCompact.image φ.continuous)
    (φ.image_interior D ▸ hD.interior_nonempty.image φ) (convex_convexHull ℝ (T : Set E))
    ((hasPushProperty_convexHull_simplex T hT hn).1.isPolyhedron.isClosed) ((φ.image_frontier D).symm.trans hfr)
  obtain ⟨G,_,_,hG⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (show Convex ℝ (φ '' D) from heq.symm ▸ convex_convexHull ℝ _)
    (φ.image_interior D ▸ hD.interior_nonempty.image φ) (hD.isPolyhedron.isCompact.image φ.continuous).isBounded
  let F := φ.trans G
  have hF : F '' frontier D = sphere (0:E) 1 := by
    change (G ∘ φ) '' _ = _
    rw [Set.image_comp, φ.image_frontier, hG]
  refine ⟨F.symm,?_⟩
  rw [← hF, F.image_symm, F.preimage_image]

theorem initial_stage {C W : Set E} (hC : IsCompact C) (hCU : C ⊆ euclideanInside)
    (hW : IsOpen W) (heW : range e ⊆ W) : Nonempty (Stage C W) := by
  obtain ⟨D,hD,hCD,hDU,hDW⟩ := BingOriginalInsideExhaustion.engulf_compact_in_neighborhood C hC hCU W hW heW
  obtain ⟨G,hG⟩ := chart_of_PL_ball hD
  exact ⟨⟨D,hD,hDU,hCD,hDW,G,hG⟩⟩

/-- Both chart increments, both protected coordinate supports, the true new
PL ball, and the two parameter gains belong to one and the same transition. -/
def Advance {C W : Set E} (Ω : Set E) (s t : Stage C W) (α β : ℝ) : Prop :=
  (∃ H J : E ≃ₜ E, IsPLHomeomorphOn H univ univ ∧ IsPLHomeomorphOn J univ univ ∧
    EqOn H id ((euclideanInside ∩ W) \ C)ᶜ ∧
    EqOn J id (((s.chart.trans H) ⁻¹' Ω) \ closedBall (0:E) 1)ᶜ ∧
    t.carrier = H '' s.carrier ∧ t.chart = J.symm.trans (s.chart.trans H) ∧
    EqOn t.chart (s.chart.trans H) (closedBall (0:E) 1)) ∧
  (∀ x : E, dist (t.chart x) (s.chart x) < α) ∧
  (∀ y : E, dist (t.chart.symm y) (s.chart.symm y) < β) ∧
  (∃ b > 0, ∀ p : S2, dist (t.chart p.val) (e p) + b ≤ dist (s.chart p.val) (e p)) ∧
  (∃ c > 0, ∀ p : S2, dist (t.chart.symm (e p)) p.val + c ≤ dist (s.chart.symm (e p)) p.val)

/-- From any supplied parametrized n4 stage, first pull its PL surface toward
the original labels. Then move the original inverse image towards the source
labels while fixing the entire closed source ball. -/
theorem exists_advance {C W Ω : Set E} (s : Stage C W) (hC : IsCompact C) (hW : IsOpen W)
    (hΩ : IsOpen Ω) (heΩ : range e ⊆ Ω) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ t : Stage C W, Advance Ω s t α β := by
  obtain ⟨H,b,hb,hH,hfix,hD,hcore,hDU,hprec,hbd,hf,hi,hgain⟩ :=
    BingParametrizedPLAdvance.actual_parameter_advance s.pl s.inside hC s.core hW s.precision
      s.chart s.boundary (half_pos hα) (half_pos hβ)
  let F := s.chart.trans H
  have hFU : F '' sphere (0:E) 1 ⊆ euclideanInside := hbd.subset.trans (hD.isPolyhedron.isClosed.frontier_subset.trans hDU)
  have hpre : F.symm '' range e ⊆ F ⁻¹' Ω := by
    rintro _ ⟨x,hx,rfl⟩
    change F (F.symm x) ∈ Ω
    simpa using heΩ hx
  obtain ⟨J,c,hc,hJ,hJfix,hclosed,hf',hi',hgain'⟩ := BingCompactPLAdvance.inverse_compact_step F hFU
    (hΩ.preimage F.continuous) hpre (half_pos hα) (half_pos hβ)
  let F' := J.symm.trans F
  have hbd' : F' '' sphere (0:E) 1 = frontier (H '' s.carrier) :=
    (hclosed.mono sphere_subset_closedBall).image_eq.trans hbd
  let t : Stage C W := ⟨H '' s.carrier,hD,hDU,hcore,hprec,F',hbd'⟩
  refine ⟨t,⟨H,J,hH,hJ,hfix,hJfix,rfl,rfl,hclosed⟩,?_,?_,⟨b,hb,?_⟩,⟨c,hc,?_⟩⟩
  · intro x
    exact (dist_triangle (F' x) (F x) (s.chart x)).trans_lt (by linarith [hf' x,hf x])
  · intro y
    exact (dist_triangle (F'.symm y) (F.symm y) (s.chart.symm y)).trans_lt (by linarith [hi' y,hi y])
  · intro p
    change dist (F' p.val) _ + _ ≤ _
    rw [hclosed (sphere_subset_closedBall p.property)]
    exact hgain p
  · intro p
    have hHfix : H (e p) = e p := hfix (fun h =>
      actualComplementPair.left_subset_compl h.1.1 (boundaryEmbedding_range.subset (mem_range_self p)))
    have hinv : H.symm (e p) = e p := H.symm_apply_eq.mpr hHfix.symm
    have he : F.symm (e p) = s.chart.symm (e p) := congrArg s.chart.symm hinv
    exact he ▸ hgain' p

/-- The second update consumes the first actual chart, its inverse and its PL ball. -/
theorem two_inherited_advances {C W Ω : Set E} (s : Stage C W) (hC : IsCompact C) (hW : IsOpen W)
    (hΩ : IsOpen Ω) (heΩ : range e ⊆ Ω) {α₀ β₀ α₁ β₁ : ℝ}
    (ha₀ : 0 < α₀) (hb₀ : 0 < β₀) (ha₁ : 0 < α₁) (hb₁ : 0 < β₁) :
    ∃ s₁ s₂ : Stage C W, Advance Ω s s₁ α₀ β₀ ∧ Advance Ω s₁ s₂ α₁ β₁ ∧
      (∃ b > 0, ∀ p : S2, dist (s₂.chart p.val) (e p) + b ≤ dist (s.chart p.val) (e p)) ∧
      (∃ c > 0, ∀ p : S2, dist (s₂.chart.symm (e p)) p.val + c ≤ dist (s.chart.symm (e p)) p.val) := by
  obtain ⟨s₁,h₁⟩ := exists_advance s hC hW hΩ heΩ ha₀ hb₀
  obtain ⟨s₂,h₂⟩ := exists_advance s₁ hC hW hΩ heΩ ha₁ hb₁
  obtain ⟨a,ha,hap⟩ := h₁.2.2.2.1
  obtain ⟨b,hb,hbp⟩ := h₂.2.2.2.1
  obtain ⟨c,hc,hcp⟩ := h₁.2.2.2.2
  obtain ⟨d,hd,hdp⟩ := h₂.2.2.2.2
  exact ⟨s₁,s₂,h₁,h₂,⟨a+b,add_pos ha hb,fun p => by linarith [hap p,hbp p]⟩,
    ⟨c+d,add_pos hc hd,fun p => by linarith [hcp p,hdp p]⟩⟩

/-- Actual dependent recursion for prescribed positive budgets. No limiting error
estimate enters the recursion. -/
theorem exists_paid_chain {C W Ω : Set E} (s : Stage C W) (hC : IsCompact C) (hW : IsOpen W)
    (hΩ : IsOpen Ω) (heΩ : range e ⊆ Ω) (α β : ℕ → ℝ)
    (hα : ∀ n, 0 < α n) (hβ : ∀ n, 0 < β n) :
    ∃ seq : ℕ → Stage C W, seq 0 = s ∧ ∀ n, Advance Ω (seq n) (seq (n+1)) (α n) (β n) := by
  classical
  choose next step using fun (n : ℕ) (x : Stage C W) => exists_advance x hC hW hΩ heΩ (hα n) (hβ n)
  let seq : ℕ → Stage C W := Nat.rec s next
  exact ⟨seq,rfl,fun n => step n (seq n)⟩

end RauzyN4.BingActualPairedStage
