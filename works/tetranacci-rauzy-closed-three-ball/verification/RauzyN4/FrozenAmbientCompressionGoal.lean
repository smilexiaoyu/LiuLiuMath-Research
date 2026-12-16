import RauzyN4.FrozenHandleReconstructionGoal

/-! Reviewable original-map image target for the next checkpoint.

This file imports only the accepted predecessor target. It does not import
the new ambient image, finite trace, generator bridge, or complexity proofs.
The hNU parameter names the literal original inclusion. It is already implied
by actual d, and allows any originally supplied proof of that same inclusion.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.AmbientCompressionGoal

open HandleReconstructionGoal ExteriorHandlePi1
set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
variable {N : Geometry.SimplicialComplex ℝ E} [Finite N.faces]
variable {D U : Set E} {r : (Fin 3 → ℝ) → E}

def NonseparatingAmbientConclusion
    (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r)
    (hNU : N.space ⊆ U) : Prop :=
  ∀ (hconn : IsConnected d.cut.space) (b : d.cut.space),
    ∃ ξ : FundamentalGroup N.space (cutInclusion d b),
      Subgroup.closure (Set.range (FundamentalGroup.map (cutInclusion d) b) ∪ {ξ}) = ⊤ ∧
      Subgroup.closure
        (Set.range (FundamentalGroup.map (ContinuousMap.inclusion d.cut_in_open) b) ∪
          {FundamentalGroup.map (ContinuousMap.inclusion hNU) (cutInclusion d b) ξ}) =
        (FundamentalGroup.map (ContinuousMap.inclusion hNU) (cutInclusion d b)).range

def SeparatingAmbientConclusion
    (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r)
    (hNU : N.space ⊆ U) : Prop :=
  ∀ (c₀ c₁ : ConnectedComponents d.cut.space), c₀ ≠ c₁ →
    (∀ w : CoreBall,
      (simplexPrismHomeomorph d.prism_homeomorph (0, w) : E) ∈
        (connectedComponentComplex d.cut c₀).space) →
    (∀ w : CoreBall,
      (simplexPrismHomeomorph d.prism_homeomorph (1, w) : E) ∈
        (connectedComponentComplex d.cut c₁).space) →
    ∀ (b₀ : (connectedComponentComplex d.cut c₀).space)
      (b₁ : (connectedComponentComplex d.cut c₁).space),
    ∃ q : Path (componentInclusion d c₀ b₀) (componentInclusion d c₁ b₁),
      Subgroup.closure
        (Set.range (FundamentalGroup.map
          ((ContinuousMap.inclusion hNU).comp (componentInclusion d c₀)) b₀) ∪
        Set.range ((fundamentalGroupChangeBasepoint
          (q.map (continuous_inclusion hNU))).toMonoidHom.comp
          (FundamentalGroup.map
            ((ContinuousMap.inclusion hNU).comp (componentInclusion d c₁)) b₁))) =
        (FundamentalGroup.map (ContinuousMap.inclusion hNU)
          (componentInclusion d c₀ b₀)).range

def FrozenAmbientCompressionGoal : Prop :=
  ∀ (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces],
    IsConnected N.space →
    ∀ (D U : Set E) (r : (Fin 3 → ℝ) → E)
      (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r)
      (hNU : N.space ⊆ U),
      SeparatingAmbientConclusion d hNU ∧ NonseparatingAmbientConclusion d hNU

end RauzyN4.AmbientCompressionGoal
