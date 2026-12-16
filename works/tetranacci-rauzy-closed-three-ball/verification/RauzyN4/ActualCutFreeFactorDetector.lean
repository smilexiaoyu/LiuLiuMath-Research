import RauzyN4.ActualTwoEndedOverlapGroups
import RauzyN4.OpenCoverRootFreeFactor
import RauzyN4.FrozenHandleReconstructionGoal

/-! The SAME actual interior cut produces an injective detector for the
restored carrier group in a binary free product.  Its left factor is the
ORIGINAL cut group at the ORIGINAL chosen cut basepoint; the literal cut
inclusion maps to inl.  No independence of a previously chosen axis loop
is assumed.  The construction also works when the cut is disconnected. -/

noncomputable section
open Set Topology Function
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.ActualCutFreeFactorDetector
open ExteriorHandlePi1 TwoEndedPrismCover HandleReconstructionGoal
open ActualTwoEndedOverlapGroups OpenCoverRootFreeFactor
open IndexedFreeProductFactorEmbedding
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

universe u

section ActualCover
variable {Y : Type u} [TopologicalSpace Y] {C B N : Set Y}
    {e : HandlePrism ≃ₜ B}

/-- Replacing the actual outer-window factor by the actual cut carrier
cancels the homotopy-equivalence map in the left triangle. -/
theorem exists_detector_of_actual_cover
    (d : ActualTwoEndedCover C N e)
    (hO : ∀ z : ↑(d.outer ∩ d.inner),
      Subsingleton (FundamentalGroup ↑(d.outer ∩ d.inner) z))
    (hCN : C ⊆ N) (b : C) :
    ∃ ψ : FundamentalGroup N ((ContinuousMap.inclusion hCN) b) →*
        Monoid.Coprod (FundamentalGroup C b)
          (OpenCoverFreeKernel.FlatSource d.outer d.inner),
      Injective ψ ∧ ψ.comp (FundamentalGroup.map (ContinuousMap.inclusion hCN) b) =
        Monoid.Coprod.inl := by
  let j : C(d.outer, N) := subsetToAmbient d.outer
  let a : C(C, d.outer) := d.outerEquiv.toFun
  have hi : j.comp a = ContinuousMap.inclusion hCN := by
    ext x
    exact d.outerPoint x
  rw [← hi]
  let μ : FundamentalGroup C b ≃* FundamentalGroup d.outer (a b) :=
    fundamentalGroupMulEquivOfHomotopyEquiv d.outerEquiv b (d.outerEquiv b) rfl
  have hμ (g : FundamentalGroup C b) : μ g = FundamentalGroup.map a b g := by
    exact (DFunLike.congr_fun
      (fundamentalGroupMulEquivOfHomotopyEquiv_toMonoidHom
        d.outerEquiv b (d.outerEquiv b) rfl) g).trans
      (eq_of_heq (fundamentalGroup_mapOfEq_heq_map a b (a b) rfl g))
  obtain ⟨ψ₀, hψ₀, hleft⟩ := exists_left_binary_detector d.outer d.inner
    d.outerOpen d.innerOpen d.cover hO (a b)
  let q := Monoid.Coprod.map μ.symm.toMonoidHom
    (MonoidHom.id (OpenCoverFreeKernel.FlatSource d.outer d.inner))
  let ψ := q.comp ψ₀
  refine ⟨ψ, (map_left_equiv_injective μ.symm).comp hψ₀, ?_⟩
  have hmap : (FundamentalGroup.map j (a b)).comp (FundamentalGroup.map a b) =
      FundamentalGroup.map (j.comp a) b := by
    ext g
    induction g using Path.Homotopic.Quotient.ind with
    | mk p => rfl
  rw [← hmap]
  ext g
  change q (ψ₀ (FundamentalGroup.map j (a b) (FundamentalGroup.map a b g))) =
    Monoid.Coprod.inl g
  have hl := DFunLike.congr_fun hleft (FundamentalGroup.map a b g)
  change ψ₀ (FundamentalGroup.map j (a b) (FundamentalGroup.map a b g)) =
    Monoid.Coprod.inl (FundamentalGroup.map a b g) at hl
  rw [hl]
  change Monoid.Coprod.inl (μ.symm (FundamentalGroup.map a b g)) =
    (Monoid.Coprod.inl g : Monoid.Coprod (FundamentalGroup C b)
      (OpenCoverFreeKernel.FlatSource d.outer d.inner))
  rw [← hμ, μ.symm_apply_apply]

end ActualCover

section ActualCut
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {N : Geometry.SimplicialComplex ℝ E} [Finite N.faces]
    {D U : Set E} {r : (Fin 3 → ℝ) → E}

def restoredCover (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r) :
    ActualTwoEndedCover d.cut.space N.space (simplexPrismHomeomorph d.prism_homeomorph) :=
  actualTwoEndedCover (simplexPrismHomeomorph d.prism_homeomorph)
    d.cut_compact.isClosed d.ball_isPLBall.isPolyhedron.isCompact.isClosed
    d.restoration (InteriorHandlePi1.simplexPrism_mem_cut_iff
      d.prism_homeomorph d.intersection_eq)

/-- This is the actual nonseparating-cut input needed by weak Kurosh.
It is stronger than a generation-only reconstruction and has no extra
cover, free-product, or kernel hypothesis. -/
theorem exists_actual_cut_detector
    (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r) (b : d.cut.space) :
    ∃ ψ : FundamentalGroup N.space (cutInclusion d b) →*
        Monoid.Coprod (FundamentalGroup d.cut.space b)
          (OpenCoverFreeKernel.FlatSource (restoredCover d).outer (restoredCover d).inner),
      Injective ψ ∧ ψ.comp (FundamentalGroup.map (cutInclusion d) b) =
        Monoid.Coprod.inl := by
  have hO : ∀ z : ↑((restoredCover d).outer ∩ (restoredCover d).inner),
      Subsingleton (FundamentalGroup ↑((restoredCover d).outer ∩ (restoredCover d).inner) z) :=
    actual_overlap_groups_trivial (simplexPrismHomeomorph d.prism_homeomorph)
      d.cut_compact.isClosed d.ball_isPLBall.isPolyhedron.isCompact.isClosed
      d.restoration (InteriorHandlePi1.simplexPrism_mem_cut_iff
        d.prism_homeomorph d.intersection_eq)
  exact exists_detector_of_actual_cover (restoredCover d) hO d.cut_in_core b

end ActualCut
end RauzyN4.ActualCutFreeFactorDetector
