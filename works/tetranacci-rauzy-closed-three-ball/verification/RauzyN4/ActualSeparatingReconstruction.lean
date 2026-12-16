import RauzyN4.ActualCutComponentPair
import RauzyN4.ActualSeparatingHandle

/-! The separating reconstruction applied to the original accepted cut.
No replacement component, connector, or factor map is assumed as an input. -/

noncomputable section
open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualSeparatingReconstruction

open HandleReconstructionGoal ActualCutComponentPair ExteriorHandlePi1
set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
variable {N : Geometry.SimplicialComplex ℝ E} [Finite N.faces]
variable {D U : Set E} {r : (Fin 3 → ℝ) → E}

/-- The actual end components have their original inclusion maps as the
two free factors of the original restored core group. -/
theorem separating_conclusion
    (hNc : IsConnected N.space)
    (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r) :
    SeparatingConclusion d := by
  intro c₀ c₁ hne h₀ h₁ b₀ b₁
  letI : Finite d.cut.faces := d.finite_faces.to_subtype
  letI : PathConnectedSpace (connectedComponentComplex d.cut c₀).space :=
    InteriorHandlePi1.pathConnectedSpace_component d.cut c₀
  letI : PathConnectedSpace (connectedComponentComplex d.cut c₁).space :=
    InteriorHandlePi1.pathConnectedSpace_component d.cut c₁
  have hcover : ((connectedComponentComplex d.cut c₀).space ∪
      (connectedComponentComplex d.cut c₁).space) ∪ d.ball = N.space := by
    rw [← cut_eq_union_of_actual_caps hNc d c₀ c₁ h₀ h₁]
    exact d.restoration
  obtain ⟨hL, hR⟩ := exact_component_cap_traces d c₀ c₁ hne h₀ h₁
  obtain ⟨hLN, hRN, q, Φ, hΦL, hΦR⟩ :=
    SeparatingHandle.exists_freeProduct_with_actual_connector
      (simplexPrismHomeomorph d.prism_homeomorph)
      (component_isClosed d c₀) (component_isClosed d c₁)
      d.ball_isPLBall.isPolyhedron.isCompact.isClosed
      (pairwise_disjoint_connectedComponentComplex_space d.cut hne)
      hcover hL hR b₀ b₁
  exact ⟨q, Φ, hΦL, hΦR⟩

end RauzyN4.ActualSeparatingReconstruction
