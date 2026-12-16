import RauzyN4.PinnedLoopCompatible

/-! Inclusion maps on literally equal carrier sets have the same
fundamental-group map.  The containment proofs are proof irrelevant. -/

noncomputable section
open Set Topology
open scoped ContinuousMap

namespace RauzyN4.LiteralSpacePi1Transport

set_option autoImplicit false
set_option Elab.async false

theorem inclusion_injective
    {E : Type*} [TopologicalSpace E] {A N A' N' : Set E}
    (hA : A' = A) (hN : N' = N) (hAN : A ⊆ N) (hA'N' : A' ⊆ N')
    (hi : ∀ x : A, Function.Injective
      (FundamentalGroup.map (ContinuousMap.inclusion hAN) x)) :
    ∀ x : A', Function.Injective
      (FundamentalGroup.map (ContinuousMap.inclusion hA'N') x) := by
  subst A'
  subst N'
  exact hi

theorem inclusion_bijective
    {E : Type*} [TopologicalSpace E] {A N A' N' : Set E}
    (hA : A' = A) (hN : N' = N) (hAN : A ⊆ N) (hA'N' : A' ⊆ N')
    (hi : ∀ x : A, Function.Bijective
      (FundamentalGroup.map (ContinuousMap.inclusion hAN) x)) :
    ∀ x : A', Function.Bijective
      (FundamentalGroup.map (ContinuousMap.inclusion hA'N') x) := by
  subst A'
  subst N'
  exact hi

end RauzyN4.LiteralSpacePi1Transport
