import RauzyN4.ActualSeparatingReconstruction
import RauzyN4.RelativeBoundaryProtection
import Mathlib.GroupTheory.Coprod.Basic

/-! The root-containing component of the SAME actual separating cut is
the left factor of an actual free-product isomorphism.  Its factor map is
the literal inclusion at the original root basepoint.  If the root lies
at the upper cap, the SAME restoring prism is reversed. -/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.ActualRootSeparatingFreeProduct

open ExteriorHandlePi1 HandleReconstructionGoal ActualCutComponentPair
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

universe u

section Binary
variable (F : Bool → Type u) [∀ i, Group (F i)]

def boolToBinary : Monoid.CoprodI F →* Monoid.Coprod (F false) (F true) :=
  Monoid.CoprodI.lift (fun
    | false => Monoid.Coprod.inl
    | true => Monoid.Coprod.inr)

def binaryToBool : Monoid.Coprod (F false) (F true) →* Monoid.CoprodI F :=
  Monoid.Coprod.lift (Monoid.CoprodI.of (i := false))
    (Monoid.CoprodI.of (i := true))

theorem binaryToBool_boolToBinary :
    (binaryToBool F).comp (boolToBinary F) = MonoidHom.id _ := by
  apply Monoid.CoprodI.ext_hom
  intro i
  cases i <;> ext g <;> simp [binaryToBool, boolToBinary]

theorem boolToBinary_binaryToBool :
    (boolToBinary F).comp (binaryToBool F) = MonoidHom.id _ := by
  apply Monoid.Coprod.hom_ext <;> ext g <;> simp [binaryToBool, boolToBinary]

def boolBinaryEquiv : Monoid.CoprodI F ≃* Monoid.Coprod (F false) (F true) :=
  MonoidHom.toMulEquiv (boolToBinary F) (binaryToBool F)
    (binaryToBool_boolToBinary F) (boolToBinary_binaryToBool F)

@[simp] theorem boolBinaryEquiv_symm_inl (g : F false) :
    (boolBinaryEquiv F).symm (Monoid.Coprod.inl g) =
      Monoid.CoprodI.of (M := F) (i := false) g := by
  change binaryToBool F (Monoid.Coprod.inl g) = _
  simp [binaryToBool]

end Binary

section ActualHandle
variable {Y : Type u} [TopologicalSpace Y] [T2Space Y]
  {L R B N : Set Y}

/-- Binary coordinates for the already constructed actual handle.  The
left source map remains the literal inclusion, with no connector. -/
theorem binary_freeProduct_of_actual_handle
    (e : HandlePrism ≃ₜ B) (hLclosed : IsClosed L) (hRclosed : IsClosed R)
    (hBclosed : IsClosed B) (hdis : Disjoint L R)
    (hcover : (L ∪ R) ∪ B = N)
    (hL : ∀ p : HandlePrism, (e p : Y) ∈ L ↔ p.1 = 0)
    (hR : ∀ p : HandlePrism, (e p : Y) ∈ R ↔ p.1 = 1)
    [PathConnectedSpace L] [PathConnectedSpace R]
    (hLN : L ⊆ N) (l₀ : L) (r₀ : R) :
    ∃ Φ : Monoid.Coprod (FundamentalGroup L l₀) (FundamentalGroup R r₀) ≃*
        FundamentalGroup N ((ContinuousMap.inclusion hLN) l₀),
      Φ.toMonoidHom.comp Monoid.Coprod.inl =
        FundamentalGroup.map (ContinuousMap.inclusion hLN) l₀ := by
  obtain ⟨hLN', hRN', q, Ψ, hΨL, hΨR⟩ :=
    SeparatingHandle.exists_freeProduct_with_actual_connector
      e hLclosed hRclosed hBclosed hdis hcover hL hR l₀ r₀
  let Φ := (boolBinaryEquiv (fundamentalGroupSourceFactor l₀ r₀)).symm.trans Ψ
  refine ⟨Φ, ?_⟩
  ext g
  change Ψ ((boolBinaryEquiv (fundamentalGroupSourceFactor l₀ r₀)).symm
    (Monoid.Coprod.inl g)) = _
  rw [boolBinaryEquiv_symm_inl]
  exact DFunLike.congr_fun hΨL g

end ActualHandle

section ActualCut
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {N : Geometry.SimplicialComplex ℝ E} [Finite N.faces]
  {D U : Set E} {r : (Fin 3 → ℝ) → E}

/-- Root-first free-product coordinates are PRODUCED from the same supplied
cut and its actual restoring ball.  The disconnected-cut premise merely
selects the separating branch.  The root may be on either cap side. -/
theorem exists_rooted_separating_freeProduct
    (hNc : IsConnected N.space)
    (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r)
    (S : Set E) (hS : IsConnected S) (hSN : S ⊆ N.space)
    (hSB : Disjoint S d.ball) (hsep : ¬ IsConnected d.cut.space) (b : S) :
    ∃ c₀ c₁ : ConnectedComponents d.cut.space, ∃ hne : c₀ ≠ c₁,
      ∃ hSc₀ : S ⊆ (connectedComponentComplex d.cut c₀).space,
      ∃ b₁ : (connectedComponentComplex d.cut c₁).space,
      ∃ Φ : Monoid.Coprod
          (FundamentalGroup (connectedComponentComplex d.cut c₀).space
            (Set.inclusion hSc₀ b))
          (FundamentalGroup (connectedComponentComplex d.cut c₁).space b₁) ≃*
        FundamentalGroup N.space (Set.inclusion hSN b),
        Φ.toMonoidHom.comp Monoid.Coprod.inl =
          FundamentalGroup.map (componentInclusion d c₀) (Set.inclusion hSc₀ b) := by
  letI : Finite d.cut.faces := d.finite_faces.to_subtype
  have hSC : S ⊆ d.cut.space := by
    intro x hx
    exact (d.restoration.symm.subset (hSN hx)).resolve_right
      (Set.disjoint_left.mp hSB hx)
  obtain ⟨c, hSc⟩ :=
    InteriorCutComponents.exists_component_containing_connected_subset d.cut hS hSC
  obtain ⟨a₀, a₁, h₀, h₁, hall⟩ := exists_actual_end_components hNc d
  have hne : a₀ ≠ a₁ := by
    intro he
    have hcut := cut_eq_union_of_actual_caps hNc d a₀ a₁ h₀ h₁
    rw [he, Set.union_self] at hcut
    apply hsep
    rw [hcut]
    exact isConnected_connectedComponentComplex_space d.cut a₁
  have hcover : ((connectedComponentComplex d.cut a₀).space ∪
      (connectedComponentComplex d.cut a₁).space) ∪ d.ball = N.space := by
    rw [← cut_eq_union_of_actual_caps hNc d a₀ a₁ h₀ h₁]
    exact d.restoration
  obtain ⟨hL, hR⟩ := exact_component_cap_traces d a₀ a₁ hne h₀ h₁
  letI : PathConnectedSpace (connectedComponentComplex d.cut a₀).space :=
    InteriorHandlePi1.pathConnectedSpace_component d.cut a₀
  letI : PathConnectedSpace (connectedComponentComplex d.cut a₁).space :=
    InteriorHandlePi1.pathConnectedSpace_component d.cut a₁
  rcases hall c with hc₀ | hc₁
  · have hSc₀ : S ⊆ (connectedComponentComplex d.cut a₀).space := hc₀ ▸ hSc
    obtain ⟨x₁, hx₁⟩ := (isConnected_connectedComponentComplex_space d.cut a₁).nonempty
    let b₁ : (connectedComponentComplex d.cut a₁).space := ⟨x₁, hx₁⟩
    obtain ⟨Φ, hΦ⟩ := binary_freeProduct_of_actual_handle
      (simplexPrismHomeomorph d.prism_homeomorph)
      (component_isClosed d a₀) (component_isClosed d a₁)
      d.ball_isPLBall.isPolyhedron.isCompact.isClosed
      (pairwise_disjoint_connectedComponentComplex_space d.cut hne)
      hcover hL hR ((component_subset_cut d a₀).trans d.cut_in_core)
      (Set.inclusion hSc₀ b) b₁
    exact ⟨a₀, a₁, hne, hSc₀, b₁, Φ, hΦ⟩
  · have hSc₁ : S ⊆ (connectedComponentComplex d.cut a₁).space := hc₁ ▸ hSc
    obtain ⟨x₀, hx₀⟩ := (isConnected_connectedComponentComplex_space d.cut a₀).nonempty
    let b₀ : (connectedComponentComplex d.cut a₀).space := ⟨x₀, hx₀⟩
    have hcover' : ((connectedComponentComplex d.cut a₁).space ∪
        (connectedComponentComplex d.cut a₀).space) ∪ d.ball = N.space := by
      rw [Set.union_comm (connectedComponentComplex d.cut a₁).space]
      exact hcover
    obtain ⟨Φ, hΦ⟩ := binary_freeProduct_of_actual_handle
      (SeparatingHandleCover.reversedPrism
        (simplexPrismHomeomorph d.prism_homeomorph))
      (component_isClosed d a₁) (component_isClosed d a₀)
      d.ball_isPLBall.isPolyhedron.isCompact.isClosed
      (pairwise_disjoint_connectedComponentComplex_space d.cut hne.symm)
      hcover'
      (SeparatingHandleCover.reversedPrism_trace_zero _ hR)
      (SeparatingHandleCover.reversedPrism_trace_one _ hL)
      ((component_subset_cut d a₁).trans d.cut_in_core)
      (Set.inclusion hSc₁ b) b₀
    exact ⟨a₁, a₀, hne.symm, hSc₁, b₀, Φ, hΦ⟩

end ActualCut
end RauzyN4.ActualRootSeparatingFreeProduct
