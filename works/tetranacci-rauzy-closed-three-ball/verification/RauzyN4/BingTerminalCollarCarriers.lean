import RauzyN4.BingTerminalCollarSelection
import RauzyN4.BingUniformDenseGeometry

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingTerminalCollarCarriers

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5500000

open BingTerminalCollarSelection

/-- Affinely reparametrize the unit interval to the actual collar slab. -/
def slabTime (τ σ : unitInterval) (hτσ : τ ≤ σ) : C(unitInterval, unitInterval) where
  toFun t := ⟨AffineMap.lineMap (τ : ℝ) (σ : ℝ) (t : ℝ),
    (convex_Icc (0 : ℝ) 1).lineMap_mem τ.property σ.property t.property⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    simp only [AffineMap.lineMap_apply_module]
    fun_prop

@[simp] theorem slabTime_zero (τ σ : unitInterval) (hτσ : τ ≤ σ) :
    slabTime τ σ hτσ 0 = τ := by
  apply Subtype.ext
  change AffineMap.lineMap (τ : ℝ) (σ : ℝ) (0 : ℝ) = (τ : ℝ)
  exact AffineMap.lineMap_apply_zero _ _

@[simp] theorem slabTime_one (τ σ : unitInterval) (hτσ : τ ≤ σ) :
    slabTime τ σ hτσ 1 = σ := by
  apply Subtype.ext
  change AffineMap.lineMap (τ : ℝ) (σ : ℝ) (1 : ℝ) = (σ : ℝ)
  exact AffineMap.lineMap_apply_one _ _

theorem slabTime_bounds (τ σ : unitInterval) (hτσ : τ ≤ σ) (t : unitInterval) :
    τ ≤ slabTime τ σ hτσ t ∧ slabTime τ σ hτσ t ≤ σ := by
  change AffineMap.lineMap (τ : ℝ) (σ : ℝ) (t : ℝ) ∈ Icc (τ : ℝ) (σ : ℝ)
  have hle : (τ : ℝ) ≤ (σ : ℝ) := hτσ
  have hlo : (τ : ℝ) ∈ Icc (τ : ℝ) (σ : ℝ) := ⟨le_rfl,hle⟩
  have hhi : (σ : ℝ) ∈ Icc (τ : ℝ) (σ : ℝ) := ⟨hle,le_rfl⟩
  exact (convex_Icc (τ : ℝ) (σ : ℝ)).lineMap_mem hlo hhi t.property

/-- The slab moves in the original collar with the original sphere labels. -/
def slabMap {Y : Type*} [TopologicalSpace Y]
    (C : C(unitInterval × S2,E)) (τ σ : unitInterval) (hτσ : τ ≤ σ)
    (p : C(Y,S2)) : C(Y × unitInterval,E) :=
  C.comp ⟨fun z => (slabTime τ σ hτσ z.2,p z.1),
    ((slabTime τ σ hτσ).continuous.comp continuous_snd).prodMk
      (p.continuous.comp continuous_fst)⟩

/-- A single compact connected subset of the parameter slab both separates its
walls and hits every label, and its actual image lies in the same terminal sphere
that carries the rooted disks. The entire slab is strictly inside the chosen side. -/
theorem stage_spans_every_label {n : ℕ} {e : C(S2,E)} {a : E} {p₀ : Fin n → S2}
    {C : C(unitInterval × S2,E)} {τ : unitInterval} {Q : Set E} {ε r₀ : ℝ}
    (s : Stage e a p₀ C τ Q ε r₀)
    (hSide : ∀ t q, t < 1 → C (t,q) ∈ connectedComponentIn (range e)ᶜ a)
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [SimplyConnectedSpace Y]
    [LocallyPathConnectedSpace Y] (p : C(Y,S2)) :
    let f := slabMap C τ s.upper s.upper_after.le p
    ∃ M : Set (Y × unitInterval), IsCompact M ∧ IsConnected M ∧
      M ⊆ f ⁻¹' s.terminal ∧ (∀ q : Y, ∃ t : unitInterval, (q,t) ∈ M) ∧
      Separates M (range (fun q : Y => (q,(0 : unitInterval))))
        (range (fun q : Y => (q,(1 : unitInterval)))) ∧
      IsCompact (f '' M) ∧ IsConnected (f '' M) ∧
      f '' M ⊆ s.terminal ∩ connectedComponentIn (range e)ᶜ a ∧
      ∀ z : Y × unitInterval, f z ∈ connectedComponentIn (range e)ᶜ a := by
  let f := slabMap C τ s.upper s.upper_after.le p
  change ∃ M : Set (Y × unitInterval), IsCompact M ∧ IsConnected M ∧
    M ⊆ f ⁻¹' s.terminal ∧ (∀ q : Y, ∃ t : unitInterval, (q,t) ∈ M) ∧
    Separates M (range (fun q : Y => (q,(0 : unitInterval))))
      (range (fun q : Y => (q,(1 : unitInterval)))) ∧
    IsCompact (f '' M) ∧ IsConnected (f '' M) ∧
    f '' M ⊆ s.terminal ∩ connectedComponentIn (range e)ᶜ a ∧
    ∀ z : Y × unitInterval, f z ∈ connectedComponentIn (range e)ᶜ a
  have f₀ (q : Y) : f (q,0) ∈ level C τ := by
    refine ⟨p q,?_⟩
    change C (τ,p q) = C (slabTime τ s.upper s.upper_after.le 0,p q)
    rw [slabTime_zero]
  have f₁ (q : Y) : f (q,1) ∈ level C s.upper := by
    refine ⟨p q,?_⟩
    change C (s.upper,p q) = C (slabTime τ s.upper s.upper_after.le 1,p q)
    rw [slabTime_one]
  obtain ⟨M,hMc,hMconn,hMsub,hits,hMsep⟩ :=
    BingUniformDenseGeometry.exists_compact_connected_spanning_lift f
      s.isPLSphere.isPolyhedron.isCompact.isClosed s.separates_walls f₀ f₁
  have hfSide (z : Y × unitInterval) : f z ∈ connectedComponentIn (range e)ᶜ a :=
    hSide _ _ ((slabTime_bounds τ s.upper s.upper_after.le z.2).2.trans_lt s.upper_before)
  refine ⟨M,hMc,hMconn,hMsub,hits,hMsep,hMc.image f.continuous,
    hMconn.image f f.continuous.continuousOn,?_,hfSide⟩
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨hMsub hz,hfSide z⟩

/-- One stage and one original collar support both coordinate budgets. Callers can
fix any earlier cutoff and any compact connected side set to protect. -/
structure ControlledStage {n : ℕ} (e : C(S2,E)) (a : E) (p : Fin n → S2)
    (C : C(unitInterval × S2,E)) (τ₀ : unitInterval) (Q : Set E)
    (G : E ≃ₜ E) (ε r₀ b₁ b₂ : ℝ) where
  lower : unitInterval
  lower_after : τ₀ < lower
  stage : Stage e a p C lower Q ε r₀
  side : ∀ t q, t < 1 → C (t,q) ∈ connectedComponentIn (range e)ᶜ a
  close : ∀ t : unitInterval, lower ≤ t → ∀ q : S2,
    dist (C (t,q)) (e q) < b₁ ∧ dist (G.symm (C (t,q))) (G.symm (e q)) < b₂

/-- Source wall separation and proximity to the very same label in both
coordinates, with the original side retained on the entire parameter slab. -/
theorem ControlledStage.carriers {n : ℕ} {e : C(S2,E)} {a : E} {p₀ : Fin n → S2}
    {C : C(unitInterval × S2,E)} {τ₀ : unitInterval} {Q : Set E}
    {G : E ≃ₜ E} {ε r₀ b₁ b₂ : ℝ}
    (s : ControlledStage e a p₀ C τ₀ Q G ε r₀ b₁ b₂)
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [SimplyConnectedSpace Y]
    [LocallyPathConnectedSpace Y] (p : C(Y,S2)) :
    let f := slabMap C s.lower s.stage.upper s.stage.upper_after.le p
    ∃ M : Set (Y × unitInterval), IsCompact M ∧ IsConnected M ∧
      M ⊆ f ⁻¹' s.stage.terminal ∧ (∀ q : Y, ∃ t : unitInterval, (q,t) ∈ M) ∧
      Separates M (range (fun q : Y => (q,(0 : unitInterval))))
        (range (fun q : Y => (q,(1 : unitInterval)))) ∧
      IsCompact (f '' M) ∧ IsConnected (f '' M) ∧
      f '' M ⊆ s.stage.terminal ∩ connectedComponentIn (range e)ᶜ a ∧
      ∀ z : Y × unitInterval, f z ∈ connectedComponentIn (range e)ᶜ a ∧
        dist (f z) (e (p z.1)) < b₁ ∧
        dist (G.symm (f z)) (G.symm (e (p z.1))) < b₂ := by
  obtain ⟨M,hMc,hMconn,hMsub,hits,hMsep,hic,hiconn,hisub,hside⟩ :=
    stage_spans_every_label s.stage s.side p
  refine ⟨M,hMc,hMconn,hMsub,hits,hMsep,hic,hiconn,hisub,?_⟩
  intro z
  exact ⟨hside z, s.close _ (slabTime_bounds _ _ s.stage.upper_after.le z.2).1 _⟩

/-- Reuse a fixed actual singular collar at any later cutoff and in any
prescribed inverse coordinate. Compactness chooses a whole controlled slab. -/
theorem exists_controlled_stage {n : ℕ} (e : C(S2,E)) (he : IsEmbedding e)
    (a : E) (ha : a ∈ (range e)ᶜ)
    (hfill : BingCircleControl.SmallCircleFilling (range e)ᶜ) (p : Fin n → S2)
    (C : C(unitInterval × S2,E)) (hEnd : ∀ q, C (1,q) = e q)
    (hSide : ∀ t q, t < 1 → C (t,q) ∈ connectedComponentIn (range e)ᶜ a)
    (τ₀ : unitInterval) (hτ₀ : τ₀ < 1)
    (Q : Set E) (hQc : IsCompact Q) (hQconn : IsConnected Q) (haQ : a ∈ Q)
    (hQside : Q ⊆ connectedComponentIn (range e)ᶜ a)
    (G : E ≃ₜ E) {ε r₀ b₁ b₂ : ℝ}
    (hε : 0 < ε) (hr₀ : 0 < r₀) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hballs : Pairwise fun i j => Disjoint (ball (e (p i)) r₀) (ball (e (p j)) r₀))
    (haBalls : ∀ i, a ∉ ball (e (p i)) r₀) :
    Nonempty (ControlledStage e a p C τ₀ Q G ε r₀ b₁ b₂) := by
  let O : Set (unitInterval × S2) := {z |
    dist (C z) (e z.2) < b₁ ∧ dist (G.symm (C z)) (G.symm (e z.2)) < b₂}
  have hO : IsOpen O := (isOpen_lt (C.continuous.dist (e.continuous.comp continuous_snd))
    continuous_const).inter (isOpen_lt ((G.symm.continuous.comp C.continuous).dist
      (G.symm.continuous.comp (e.continuous.comp continuous_snd))) continuous_const)
  have hOEnd (q : S2) : (1,q) ∈ O := by
    change dist (C (1,q)) (e q) < b₁ ∧ dist (G.symm (C (1,q))) (G.symm (e q)) < b₂
    rw [hEnd, dist_self, dist_self]
    exact ⟨hb₁,hb₂⟩
  obtain ⟨τ,hτ₀τ,hτ,hclose⟩ := exists_uniform_final_slice hO hOEnd hτ₀
  obtain ⟨s⟩ := exists_stage e he a ha hfill p C hEnd hSide τ hτ Q hQc hQconn haQ hQside
    hε hr₀ hballs haBalls
  exact ⟨⟨τ,hτ₀τ,s,hSide,hclose⟩⟩

open BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere

/-- The original projected-prefix boundary supplies the same one-sided singular
collar once, before any subsequent stage chooses a cutoff, window, or chart. -/
theorem exists_fixed_word_terminal_collar (a : E) (ha : a ∈ fixedWordBoundaryᶜ) :
    ∃ C : C(unitInterval × S2,E), (∀ q, C (1,q) = boundaryEmbedding q) ∧
      (∀ t q, t < 1 → C (t,q) ∈ connectedComponentIn fixedWordBoundaryᶜ a) := by
  rw [fixedWordBoundary_eq_embedding_range] at ha ⊢
  obtain ⟨_,C,_,_,_,hEnd,hSide,_⟩ := BingSphereSideCollar.exists_original_sphere_side_collar
    boundaryEmbedding boundaryEmbedding_isClosedEmbedding.isEmbedding a ha
    OriginalComplementOneULCCertified.boundary_embedding_small_circle_filling
    (show (0 : ℝ) < 1 by norm_num)
  exact ⟨C,hEnd,hSide⟩

/-- The fixed-word frontier takes the certified local filling directly. The
compact side set, cutoff and coordinate chart can change between stages of the
same fixed-word collar. All later label patches use the returned terminal sphere. -/
theorem exists_fixed_word_controlled_stage {n : ℕ}
    (a : E) (ha : a ∈ fixedWordBoundaryᶜ) (p : Fin n → S2)
    (C : C(unitInterval × S2,E)) (hEnd : ∀ q, C (1,q) = boundaryEmbedding q)
    (hSide : ∀ t q, t < 1 → C (t,q) ∈ connectedComponentIn fixedWordBoundaryᶜ a)
    (τ₀ : unitInterval) (hτ₀ : τ₀ < 1)
    (Q : Set E) (hQc : IsCompact Q) (hQconn : IsConnected Q) (haQ : a ∈ Q)
    (hQside : Q ⊆ connectedComponentIn fixedWordBoundaryᶜ a)
    (G : E ≃ₜ E) {ε r₀ b₁ b₂ : ℝ}
    (hε : 0 < ε) (hr₀ : 0 < r₀) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hballs : Pairwise fun i j =>
      Disjoint (ball (boundaryEmbedding (p i)) r₀) (ball (boundaryEmbedding (p j)) r₀))
    (haBalls : ∀ i, a ∉ ball (boundaryEmbedding (p i)) r₀) :
    Nonempty (ControlledStage boundaryEmbedding a p C τ₀ Q G ε r₀ b₁ b₂) := by
  rw [fixedWordBoundary_eq_embedding_range] at ha hSide hQside
  exact exists_controlled_stage boundaryEmbedding boundaryEmbedding_isClosedEmbedding.isEmbedding
    a ha OriginalComplementOneULCCertified.boundary_embedding_small_circle_filling p
    C hEnd hSide τ₀ hτ₀ Q hQc hQconn haQ hQside G hε hr₀ hb₁ hb₂ hballs haBalls

/-- Distinct labels on the original boundary also supply the disjoint window
radius. The caller only supplies the positive physical and inverse budgets. -/
theorem exists_fixed_word_controlled_stage_of_distinct_labels {n : ℕ}
    (a : E) (ha : a ∈ fixedWordBoundaryᶜ) (p : Fin n → S2) (hp : Function.Injective p)
    (C : C(unitInterval × S2,E)) (hEnd : ∀ q, C (1,q) = boundaryEmbedding q)
    (hSide : ∀ t q, t < 1 → C (t,q) ∈ connectedComponentIn fixedWordBoundaryᶜ a)
    (τ₀ : unitInterval) (hτ₀ : τ₀ < 1)
    (Q : Set E) (hQc : IsCompact Q) (hQconn : IsConnected Q) (haQ : a ∈ Q)
    (hQside : Q ⊆ connectedComponentIn fixedWordBoundaryᶜ a)
    (G : E ≃ₜ E) {ε b₁ b₂ : ℝ} (hε : 0 < ε) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ Nonempty (ControlledStage boundaryEmbedding a p C τ₀ Q G ε r₀ b₁ b₂) := by
  have ha' : a ∈ (range boundaryEmbedding)ᶜ := by
    rw [← fixedWordBoundary_eq_embedding_range]
    exact ha
  obtain ⟨r₀,hr₀,hballs,haBalls⟩ := exists_root_window_radius boundaryEmbedding
    boundaryEmbedding_isClosedEmbedding.isEmbedding a ha' p hp
  exact ⟨r₀,hr₀,exists_fixed_word_controlled_stage a ha p C hEnd hSide τ₀ hτ₀ Q hQc
    hQconn haQ hQside G hε hr₀ hb₁ hb₂ hballs haBalls⟩

end RauzyN4.BingTerminalCollarCarriers
