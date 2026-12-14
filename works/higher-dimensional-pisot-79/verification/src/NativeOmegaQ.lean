/-
Copyright (c) 2026 Chunqing Liu and Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

The one shared native diagonal quotient.  X is the original legal 12-letter
interval hull with the true phi/1 roof from NativeModels/PhysicalMaps.
-/
import PhysicalMaps
import DiagonalQuotient

noncomputable section

open Set MeasureTheory Topology
open LiuLiuMath.Pisot79.SpectralBridge

namespace Pisot79.Native

abbrev OmegaQ := Quotient (MulAction.orbitRel Rule.G (X × X))

def quotientMap : X × X → OmegaQ := diagonalProjection Rule.G X

instance : DeckFlowCommutes Rule.G X where
  commute := deck_flow

instance : SecondCountableTopology OmegaQ := diagonalQuotient_secondCountable Rule.G X

instance : BorelSpace OmegaQ := diagonalQuotient_borel Rule.G X

theorem quotientMap_isQuotientMap : IsQuotientMap quotientMap :=
  diagonalProjection_isQuotientMap Rule.G X

theorem quotientMap_continuous : Continuous quotientMap :=
  diagonalProjection_continuous Rule.G X

theorem quotientMap_measurable : Measurable quotientMap :=
  diagonalProjection_measurable Rule.G

theorem quotientMap_physical (t : ℝ × ℝ) (x y : X) :
    quotientMap (t.1 +ᵥ x, t.2 +ᵥ y) = t +ᵥ quotientMap (x, y) :=
  diagonalProjection_physical t x y

theorem quotientMap_horizontal (t : ℝ) (x y : X) :
    quotientMap (t +ᵥ x, y) = (t, (0 : ℝ)) +ᵥ quotientMap (x, y) :=
  diagonalProjection_horizontal t x y

def quotientMeasure (μ : Measure X) : Measure OmegaQ := diagonalMeasure Rule.G μ

instance (μ : Measure X) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (quotientMeasure μ) := diagonalMeasure_probability Rule.G μ

theorem quotientMap_preserving (μ : Measure X) :
    MeasurePreserving quotientMap (μ.prod μ) (quotientMeasure μ) :=
  diagonalProjection_preserving Rule.G μ

instance (μ : Measure X) [IsProbabilityMeasure μ] [VAddInvariantMeasure ℝ X μ] :
    VAddInvariantMeasure (ℝ × ℝ) OmegaQ (quotientMeasure μ) :=
  diagonalInvariantMeasure μ

end Pisot79.Native
