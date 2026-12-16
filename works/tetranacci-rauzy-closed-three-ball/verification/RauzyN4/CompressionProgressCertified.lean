import RauzyN4.FrozenCompressionProgressGoal
import RauzyN4.EssentialDiskBridge
import RauzyN4.BoundarySurgeryCertified
import RauzyN4.ActualBoundaryComplexity
import RauzyN4.ActualCompressionTermination

/-! One produced essential disk, one actual cut, and all cross-stage outputs.
The final incompressible alternative is not asserted to be a ball. -/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.CompressionProgressCertified

open EssentialDiskGoal InteriorCompressionGoal HandleReconstructionGoal
open AmbientCompressionGoal BoundarySurgeryGoal ActualBoundaryComplexityGoal
open CompressionProgressGoal
set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- Noninjectivity of the literal boundary-to-core inclusion produces the
same disk and cut for every reconstruction, whole-boundary, and intrinsic
complexity conclusion. -/
theorem actual_essential_compression_with_progress
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (hNc : IsConnected N.space)
    (hdim : Module.finrank ℝ E = 3)
    (c : ConnectedComponents (boundaryComplex 3 N).space)
    (x : (connectedComponentComplex (boundaryComplex 3 N) c).space)
    (hnot : ¬ Function.Injective
      (FundamentalGroup.map (boundaryComponentInclusion N c) x))
    (U : Set E) (hU : IsOpen U) (hNU : N.space ⊆ U) :
    CompressionProgressOutput N c U hNU := by
  obtain ⟨D, r, hr, hDN, hDfront, hboundary, hnon, d, hsep, hnsep, hasep, hansep⟩ :=
    EssentialDiskBridge.actual_essential_compression_of_noninjective
      N hN hNc hdim c x hnot U hU hNU
  obtain ⟨hwhole, hfront, hdis, hcases⟩ :=
    BoundarySurgeryCertified.original_frozen_goal N hN hdim D U r d c hboundary hnon
  have hcost := ActualBoundaryComplexity.original_frozen_goal
    N hN hdim D U r d c hboundary hnon
  exact ⟨D, r, hr, hDN, hDfront, hboundary, hnon, d,
    hsep, hnsep, hasep, hansep, hwhole, hfront, hdis, hcases, hcost⟩

/-- The independent combined target is consumed without changing any input. -/
theorem original_frozen_goal : FrozenCompressionProgressGoal (E := E) := by
  intro N instN hN hNc hdim c x hnot U hU hNU
  exact actual_essential_compression_with_progress N hN hNc hdim c x hnot U hU hNU

/-- The next-stage alternative produces strict progress internally whenever
a literal boundary inclusion is noninjective. -/
theorem boundary_incompressible_or_strict_actual_progress
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (hNc : IsConnected N.space)
    (hdim : Module.finrank ℝ E = 3)
    (U : Set E) (hU : IsOpen U) (hNU : N.space ⊆ U) :
    (∀ (c : ConnectedComponents (boundaryComplex 3 N).space)
      (x : (connectedComponentComplex (boundaryComplex 3 N) c).space),
      Function.Injective (FundamentalGroup.map (boundaryComponentInclusion N c) x)) ∨
    ∃ c : ConnectedComponents (boundaryComplex 3 N).space,
      CompressionProgressOutput N c U hNU := by
  by_cases hall : ∀ (c : ConnectedComponents (boundaryComplex 3 N).space)
      (x : (connectedComponentComplex (boundaryComplex 3 N) c).space),
      Function.Injective (FundamentalGroup.map (boundaryComponentInclusion N c) x)
  · exact Or.inl hall
  · push_neg at hall
    obtain ⟨c, x, hnot⟩ := hall
    exact Or.inr ⟨c, actual_essential_compression_with_progress
      N hN hNc hdim c x hnot U hU hNU⟩

/-- Zero total boundary complexity precludes a noninjective actual boundary
inclusion. This is an incompressibility conclusion, not a ball-recognition
or terminal-completion theorem. -/
theorem boundary_injective_of_complexity_zero
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (hNc : IsConnected N.space)
    (hdim : Module.finrank ℝ E = 3)
    (hzero : boundaryComplexity N = 0)
    (c : ConnectedComponents (boundaryComplex 3 N).space)
    (x : (connectedComponentComplex (boundaryComplex 3 N) c).space) :
    Function.Injective (FundamentalGroup.map (boundaryComponentInclusion N c) x) := by
  by_contra hnot
  obtain ⟨D, r, hr, hDN, hDfront, hboundary, hnon, d,
      hsep, hnsep, hasep, hansep, hwhole, hfront, hdis, hcases, hcost⟩ :=
    actual_essential_compression_with_progress N hN hNc hdim c x hnot
      Set.univ isOpen_univ (subset_univ _)
  rw [hzero] at hcost
  exact Nat.not_lt_zero _ hcost

end RauzyN4.CompressionProgressCertified
