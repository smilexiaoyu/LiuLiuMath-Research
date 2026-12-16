import RauzyN4.InteriorCompressionCertified
import DifferentialGeometry.Topology.VanKampen.HomotopyEquivalentFreeProductCover

/-! Independent original-map target for reconstructing the actual core after
the already accepted cut. No open cover, deformation, generation statement or
free-product isomorphism is supplied as an input. -/

noncomputable section
open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.HandleReconstructionGoal

set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
variable {N : Geometry.SimplicialComplex ℝ E} [Finite N.faces]
variable {D U : Set E} {r : (Fin 3 → ℝ) → E}

def cutInclusion (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r) :
    C(d.cut.space, N.space) := ContinuousMap.inclusion d.cut_in_core

def componentInclusion (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r)
    (c : ConnectedComponents d.cut.space) :
    C((connectedComponentComplex d.cut c).space, N.space) :=
  ContinuousMap.inclusion (fun _ hx => d.cut_in_core
    ((iUnion_connectedComponentComplex_space d.cut).subset (mem_iUnion.mpr ⟨c, hx⟩)))

/-- For distinct actual end components, a connector is produced together with
the free-product isomorphism. The factors are the literal original inclusions,
at any originally chosen factor basepoints. The connector is not an arbitrary
extra input whose replacement could destroy the generating property. -/
def SeparatingConclusion
    (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r) : Prop :=
  ∀ (c₀ c₁ : ConnectedComponents d.cut.space), c₀ ≠ c₁ →
    (∀ z : ExteriorHandlePi1.CoreBall,
      (ExteriorHandlePi1.simplexPrismHomeomorph d.prism_homeomorph (0, z) : E) ∈
        (connectedComponentComplex d.cut c₀).space) →
    (∀ z : ExteriorHandlePi1.CoreBall,
      (ExteriorHandlePi1.simplexPrismHomeomorph d.prism_homeomorph (1, z) : E) ∈
        (connectedComponentComplex d.cut c₁).space) →
    ∀ (b₀ : (connectedComponentComplex d.cut c₀).space)
      (b₁ : (connectedComponentComplex d.cut c₁).space),
    ∃ q : Path (componentInclusion d c₀ b₀) (componentInclusion d c₁ b₁),
    ∃ e : fundamentalGroupSourceFreeProduct b₀ b₁ ≃*
      FundamentalGroup N.space (componentInclusion d c₀ b₀),
      e.toMonoidHom.comp
          (Monoid.CoprodI.of (M := fundamentalGroupSourceFactor b₀ b₁) (i := false)) =
        FundamentalGroup.map (componentInclusion d c₀) b₀ ∧
      e.toMonoidHom.comp
          (Monoid.CoprodI.of (M := fundamentalGroupSourceFactor b₀ b₁) (i := true)) =
        (fundamentalGroupChangeBasepoint q).toMonoidHom.comp
          (FundamentalGroup.map (componentInclusion d c₁) b₁)

/-- For a connected actual cut, the original inclusion image and at most one
additional loop generate the original core group, at every original basepoint.
Independence of that loop is not included in this generation-only target. -/
def NonseparatingConclusion
    (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r) : Prop :=
  IsConnected d.cut.space → ∀ b : d.cut.space,
    ∃ γ : FundamentalGroup N.space (cutInclusion d b),
      Subgroup.closure
        (Set.range (FundamentalGroup.map (cutInclusion d) b) ∪ {γ}) = ⊤

def FrozenHandleReconstructionGoal : Prop :=
  ∀ (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces],
    IsConnected N.space →
    ∀ (D U : Set E) (r : (Fin 3 → ℝ) → E)
      (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r),
    SeparatingConclusion d ∧ NonseparatingConclusion d

end RauzyN4.HandleReconstructionGoal
