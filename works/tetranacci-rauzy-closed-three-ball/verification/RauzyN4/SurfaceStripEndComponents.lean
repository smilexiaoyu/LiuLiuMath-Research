import RauzyN4.PinnedLoopCompatible

/-!
The entire end arc of an actual proper surface strip lies in the
actual boundary component containing its central point.  The proof
uses its actual continuous interval image and the connected-component
identity, not an assumption about the surrounding strip.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.SurfaceStripEndComponents

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private abbrev I : Set ℝ := Icc (0 : ℝ) 1
private abbrev J : Set ℝ := Icc (-1 : ℝ) 1
private abbrev Rect : Set (ℝ × ℝ) := I ×ˢ J

theorem whole_end_in_component
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {ρ : ℝ × ℝ → E} {W : Set E}
    (hρ : IsPLHomeomorphOn ρ Rect W)
    (hproper : ∀ p ∈ Rect,
      ρ p ∈ (boundaryComplex 2 K).space ↔ p.1 = 0 ∨ p.1 = 1)
    (i : ℝ) (hi : i = 0 ∨ i = 1)
    (c : ConnectedComponents (boundaryComplex 2 K).space)
    (hc : ρ (i, 0) ∈ (connectedComponentComplex (boundaryComplex 2 K) c).space) :
    ∀ s ∈ J, ρ (i, s) ∈ (connectedComponentComplex (boundaryComplex 2 K) c).space := by
  let B := boundaryComplex 2 K
  letI : Finite B.faces := (boundaryComplex_faces_finite 2 K).to_subtype
  have hiI : i ∈ I := by rcases hi with rfl | rfl <;> norm_num
  let F : Set E := ρ '' (({i} : Set ℝ) ×ˢ J)
  have hsub : ({i} : Set ℝ) ×ˢ J ⊆ Rect := by
    intro p hp
    have he : p.1 = i := hp.1
    exact ⟨he.symm ▸ hiI, hp.2⟩
  have hF : IsConnected F :=
    (isConnected_singleton.prod (isConnected_Icc (show (-1 : ℝ) ≤ 1 by norm_num))).image ρ
      (hρ.isPiecewiseAffineOn.continuousOn.mono hsub)
  have hFB : F ⊆ B.space := by
    rintro x ⟨p, hp, rfl⟩
    apply (hproper p (hsub hp)).mpr
    have he : p.1 = i := hp.1
    exact he.symm ▸ hi
  have hmid : ρ (i, 0) ∈ F := ⟨(i, 0), ⟨rfl, by norm_num⟩, rfl⟩
  have hFc : F ⊆ (connectedComponentComplex B c).space := by
    rw [connectedComponentComplex_space_eq_connectedComponentIn B c hc]
    exact hF.isPreconnected.subset_connectedComponentIn hmid hFB
  intro s hs
  exact hFc ⟨(i, s), ⟨rfl, hs⟩, rfl⟩

/-- The exact end hypotheses required by the actual connected
proper-arc complement producer. -/
theorem ends_in_distinct_components
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {ρ : ℝ × ℝ → E} {W : Set E}
    (hρ : IsPLHomeomorphOn ρ Rect W)
    (hproper : ∀ p ∈ Rect,
      ρ p ∈ (boundaryComplex 2 K).space ↔ p.1 = 0 ∨ p.1 = 1)
    (c₀ c₁ : ConnectedComponents (boundaryComplex 2 K).space) (hc : c₁ ≠ c₀)
    (h₀ : ρ (0, 0) ∈ (connectedComponentComplex (boundaryComplex 2 K) c₀).space)
    (h₁ : ρ (1, 0) ∈ (connectedComponentComplex (boundaryComplex 2 K) c₁).space) :
    (∀ s ∈ J, ρ (0, s) ∈ (connectedComponentComplex (boundaryComplex 2 K) c₀).space) ∧
    (∀ s ∈ J, ρ (1, s) ∉ (connectedComponentComplex (boundaryComplex 2 K) c₀).space) := by
  letI : Finite (boundaryComplex 2 K).faces := (boundaryComplex_faces_finite 2 K).to_subtype
  refine ⟨whole_end_in_component K hρ hproper 0 (Or.inl rfl) c₀ h₀, ?_⟩
  intro s hs hsc₀
  exact disjoint_left.mp (pairwise_disjoint_connectedComponentComplex_space (boundaryComplex 2 K) hc)
    (whole_end_in_component K hρ hproper 1 (Or.inr rfl) c₁ h₁ s hs) hsc₀

end RauzyN4.SurfaceStripEndComponents
