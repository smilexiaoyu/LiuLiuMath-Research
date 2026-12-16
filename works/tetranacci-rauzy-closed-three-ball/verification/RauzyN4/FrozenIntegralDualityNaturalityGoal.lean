import RauzyN4.IntegralComplementRestriction

noncomputable section
open Set Topology
open DifferentialGeometry.Topology
namespace RauzyN4.IntegralDualityNaturalityGoal
open IntegralComplementRestriction IntegralComplementDegreeOneCertified
set_option autoImplicit false
set_option Elab.async false

/-- The two arrows are fixed independently: original complement inclusion,
and restriction on the SAME open-neighborhood representatives. No naturality
square, family of compatible choices, or zero map is an input. -/
def IntegralDualityNaturalityGoal : Prop :=
  ∀ (K L : Set SphereThree) (hK : IsClosed K) (hL : IsClosed L) (hKL : K ⊆ L),
    (integralSingularHomologyMap 1 (complementInclusion hKL)).comp
        (complementEquiv L hL).toLinearMap =
      (complementEquiv K hK).toLinearMap.comp (restrict hKL 1)

/-- Detection of zero for the literal map, not only elementwise abstract
isomorphisms of source and target groups. -/
def IntegralDualityZeroDetectionGoal : Prop :=
  ∀ (K L : Set SphereThree) (hK : IsClosed K) (hL : IsClosed L) (hKL : K ⊆ L),
    integralSingularHomologyMap 1 (complementInclusion hKL) = 0 ↔ restrict hKL 1 = 0

end RauzyN4.IntegralDualityNaturalityGoal
